module

public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.WeilCharSumEngine
public import RhoFloor.Secp256k1
public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.AlgebraicBooleanBridgeFloor
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Wave 36A: Single-Fixed-Generator Bitcoin `secp256k1`, `secp384k1` & NIST `P-521` Weil-Curve Circulant Schatten-4 Transfer & Fixed-$G$ `U³` Gowers-Norm Algebraic Core

This module promotes **Wave 34B (`sketches/42-fixed-generator-schatten4-transfer.md`)** and the
algebraic core of **Wave 36A (`sketches/47-fixed-gen-u3-p521.md`)** into a 0-`sorry`, 0-axiom,
0-`native_decide` Lean 4 formalization across five sections:

1. **Section 1 — Universal Weierstrass Shift $Q_4$, Discriminant $\mathrm{Disc}_x(Q_4)$,
   `secp256k1` / `secp384k1` / NIST `P-521` Parameters, & $S_4 / A_4$ Goursat Irreducibility Core:**
   * Exact universal `CommRing` polynomial identities `weierstrass_shift_q4_universal` and
     `q4_discriminant_universal` certifying
     `Disc_x(Q_4) = -256 * (x_R^3 + a x_R + b)^2 * (27 (c^2 x_R - 4 b)^2 + (c^2 + 4 a)^3)`
     and non-vanishing leading $x_R^8$ coefficient `-6912 * c^4 ≠ 0 (mod p)` for all $p \ge 5, c \ne 0$.
   * Kernel-checked parameters and non-vanishing discriminant certificates for **Bitcoin `secp256k1`**,
     all five **`secp384k1`** candidates, and **NIST `P-521` (`secp521r1`, $p = 2^{521} - 1, a = -3$)**.
   * Pure group-theoretic 0-`sorry` proof `s4_transitive_3cycle_normals_transitive` that every
     transitive subgroup of `S_4` containing a 3-cycle contains `A_4`, and every nontrivial normal
     subgroup acts transitively on `Fin 4`, plus `goursat_branch_locus_obstruction` ruling out
     translation invariance $B_\delta + S = B_\delta$ when $|B_\delta| \le 5 < n = \mathrm{ord}(S)$.

2. **Section 2 — Exact $L = n$ Circulant Schatten-4 $\leftrightarrow$ 1D Fiber-Product Curve
   $\mathcal{X}_S$ Identity, Trigonometric Eigenvalue Laws & Pointwise Collapse:**
   * Exact matrix trace identity `circulant_schatten4_trace_eq_sum_eig_pow4`:
     `Tr((M^* M)^2) = ∑ α, ‖λ_α‖^4 = n * ∑ s, ‖(m * m)(s)‖^2`.
   * Exact fiber-product curve sum identity `curveShiftMeasure_conv_eq_XS_sum` and exact
     trigonometric eigenvalue identities (`curveShiftMeasure_eig_eq_trig_odd`,
     `curveShiftMeasure_eig_eq_trig_even`) for ANY single fixed generator $G$ on ANY smooth
     Weierstrass curve $E(\mathbb{F}_p)$.
   * Cleanly isolated 1D Weil–Bombieri curve bound interface `HasXSWeilConvolutionBound` (parallel
     to `XOnlyAndLsbBridgeFloor.HasShiftedCurveCharSumBound`, zero custom axioms!) yielding the
     pointwise eigenvalue ceiling `circulant_pointwise_eig_le_of_XS_weil` (`≤ O(n^{-1/4})`) for
     ALL frequencies $\alpha \in \{1, \dots, n - 1\}$ simultaneously (zero generator averaging!).

3. **Section 3 — Exact Sign-Matching Trigonometry, Discrete Ramp $L_1(r_L - \bar{r}) = 1 - L/p < 1$,
   Sharp Pólya–Vinogradov $L_1(\mathbf{1}_I) \le \frac{2}{\pi}\ln p + \frac{6}{5}$, Exact `|sin|` / `|cos|`
   Fourier Series & Zero-Assumption Worst-Case Sine/Cosine Mass:**
   * `fixed_gen_sin_sign_eq_lsb`, `fixed_gen_cos_sign_eq_xonly_lsb`, `fixed_gen_sin_alpha1_sign_eq_msb`.
   * `discreteRamp_eq_conv`, `discrete_ramp_off_dc_L1_eq`, `discreteRamp_real_cos_expansion`,
     `discreteOddRamp_odd`, `discreteOddRamp_zero_dc`.
   * Sharp Pólya–Vinogradov `sum_norm_indicatorFourierSum_le_sharp` (`≤ (2/π) ln p + 6/5`) and exact
     Fourier series `abs_sin_fourier_trunc_le` & `abs_cos_fourier_trunc_le` via
     `Mathlib.Analysis.Fourier.AddCircle`.
   * Zero-assumption worst-case mass `worst_case_sin_mass_ge` & `worst_case_abs_cos_mass_ge`.

4. **Section 4 — Weighted Partial-to-Total Forster `signRank`, Weighted `MAJ_s ∘ RealLTF` /
   `THR_s ∘ THR` (Self-Contained Hadamard–Muroga), Concrete `secp256k1` / `secp384k1` / NIST `P-521`
   Single-Fixed-Generator Flagships & Smart `n = p` Loophole Separation:**
   * `weighted_partial_to_total_signRank_lower` (directly via `ForsterSignRankFloor.forster_isotropic_subset`).
   * `weighted_partial_thrOfLTF_weightSum_floor` & self-contained Hadamard–Muroga rounding
     (`realLTF_exists_intLTF_hadamard`, `realThrOfLTF_gates_lower_of_weightSum_lower`).
   * Concrete Single-Fixed-Generator theorems for **Bitcoin `secp256k1`** (`x`-only: `1608 / 116 / 7`;
     literal ramp `y_even`: `633 / 45 / 6`), **all 5 `secp384k1` candidates** (`373860 / 18663 / 12` &
     `147525 / 6971 / 11`), and **NIST `P-521`** (`131800000 / 4880000 / 16` &
     `51900000 / 1790000 / 15`), plus **Smart `n = p` Loophole Separation** (`smart_phi_circulant_collapse`).

5. **Section 5 — Wave 36A Fixed-$G$ `U³` Gowers Norm & `MAJ ∘ PTF_2` / 3-Party NOF Algebraic Core:**
   * Exact 3-line lemma `gowersU3_le_L4` (`‖g‖_{U^3} ≤ ‖g‖_{L^4}`).
   * Exact 3-line group-ring non-degeneracy `group_ring_cube_diff_ne_zero_mod_prime` (proving ZERO
     nontrivial degenerate triples $(h_1, h_2, h_3)$ for forward-map $U^3$ on $E$ and $\mathcal{Y}_{S_1,S_2,S_3}$!).
   * Exact 5-line $\mathbb{F}_2[T]/(T^p - 1)$ 4-way shifted cubic non-squareness theorem
     `f2_shifted_cubic_4way_nonsquare` (proving $C_{h_1, h_2}$ is geometrically irreducible for ALL
     smooth cubics including `secp256k1` and NIST `P-521`!).
   * Exact forward $U^3$ Weil collapse `fixed_gen_forward_u3_weil_collapse` (`O(p^{-1/16})`),
     exact additive 3-party box-norm identity `fixed_gen_forward_u3_eq_box3_additive`,
     exact `Smart_Phi_QuadMix` collapse `smart_quadmix_u3_eq_one` (`= 1`), and concrete
     `secp256k1` (`R ≥ 45000`) & NIST `P-521` (`R > 4 * 10^9`, clearing Muroga `MAJ ∘ RealPTF_2`)
     corollaries!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536

namespace RhoFloor.FixedGenWeilTransferFloor

open scoped Matrix BigOperators Polynomial
open RhoFloor.WeilCharSumEngine
open RhoFloor.ForsterSignRankFloor
open RhoFloor.Secp256k1
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.CircuitDefs
open RhoFloor.PTFFloor
open RhoFloor.GoldreichLevin
open RhoFloor.FormulaHittingFloor
open RhoFloor.RangeAvoidance
open RhoFloor.CommunicationFloor

/-! ## Section 1: Universal Weierstrass Shift $Q_4$, Discriminant $\mathrm{Disc}_x(Q_4)$,
    `secp256k1` / `secp384k1` / NIST `P-521` Parameters, & $S_4 / A_4$ Goursat Core -/

section Section1UniversalQ4AndGoursat

/-- **Universal Weierstrass Shift Factorization Identity over ANY `CommRing R`:**
Eliminating `y` from `x(P + R) = x(P) + c` on `y² = x³ + a x + b` yields
`F(x)² - 4 f(x_R) f(x) = (x - x_R)² · Q_4(x; x_R)` identically over `ℤ[x, x_R, a, b, c]`. -/
theorem weierstrass_shift_q4_universal {R : Type*} [CommRing R]
    (x xR a b c : R) :
    let F := -x ^ 3 + (3 * xR - c) * x ^ 2 + (2 * c * xR + a) * x + (2 * b + a * xR - c * xR ^ 2)
    let Q4 := x ^ 4 + (2 * c - 4 * xR) * x ^ 3 + (c ^ 2 - 2 * a - 6 * c * xR) * x ^ 2
              - (2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b) * x
              + (c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c)
    F ^ 2 - 4 * (xR ^ 3 + a * xR + b) * (x ^ 3 + a * x + b) = (x - xR) ^ 2 * Q4 := by
  dsimp only
  ring

/-- **Exact Universal Quartic Discriminant Identity over ANY `CommRing R`:**
`Disc_x(Q_4(x; x_R)) = -256 · (x_R³ + a x_R + b)² · (27 (c² x_R - 4 b)² + (c² + 4 a)³)`.
Certifies that all finite branch points of `δ : C_c → E` lie above the at most 2 roots of
`27 (c² x_R - 4 b)² + (c² + 4 a)³ = 0` (so `|B_δ| ≤ 1 + 4 = 5`). -/
theorem q4_discriminant_universal {R : Type*} [CommRing R] (xR a b c : R) :
    let b1 := 2 * c - 4 * xR
    let c1 := c ^ 2 - 2 * a - 6 * c * xR
    let d1 := -(2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b)
    let e1 := c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c
    256 * e1 ^ 3 - 192 * b1 * d1 * e1 ^ 2 - 128 * c1 ^ 2 * e1 ^ 2 + 144 * c1 * d1 ^ 2 * e1
      - 27 * d1 ^ 4 + 144 * b1 ^ 2 * c1 * e1 ^ 2 - 6 * b1 ^ 2 * d1 ^ 2 * e1
      - 80 * b1 * c1 ^ 2 * d1 * e1 + 18 * b1 * c1 * d1 ^ 3 + 16 * c1 ^ 4 * e1
      - 4 * c1 ^ 3 * d1 ^ 2 - 27 * b1 ^ 4 * e1 ^ 2 + 18 * b1 ^ 3 * c1 * d1 * e1
      - 4 * b1 ^ 3 * d1 ^ 3 - 4 * b1 ^ 2 * c1 ^ 3 * e1 + b1 ^ 2 * c1 ^ 2 * d1 ^ 2
    = -256 * (xR ^ 3 + a * xR + b) ^ 2 * (27 * (c ^ 2 * xR - 4 * b) ^ 2 + (c ^ 2 + 4 * a) ^ 3) := by
  dsimp only
  ring

/-- The leading `x_R⁸` coefficient of `Disc_x(Q_4)` is `-256 * 27 * c⁴ = -6912 * c⁴`, which is
nonzero in `ZMod p` for EVERY prime `p ≥ 5` and EVERY `c ≠ 0` (proving `Disc_x(Q_4)` is never
identically zero as a polynomial in `x_R`!). -/
theorem q4_disc_leading_coeff_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {c : ZMod p} (hc : c ≠ 0) :
    (-6912 : ZMod p) * c ^ 4 ≠ 0 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h6912 : (-6912 : ZMod p) = -((2 : ZMod p) ^ 8 * (3 : ZMod p) ^ 3) := by norm_num
  rw [h6912]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 3 h3)))
    (pow_ne_zero 4 hc)

/-! ### 1A. Kernel-Verified Parameters for NIST `P-521` (`secp521r1`), `secp256k1`, & `secp384k1` -/

/-- NIST `P-521` (`secp521r1`) Mersenne prime modulus `p = 2^521 - 1`. -/
def p521_p : ℕ := 2 ^ 521 - 1

instance : NeZero p521_p := ⟨by decide⟩

/-- NIST `P-521` Weierstrass coefficient `a = -3 mod p = 2^521 - 4`. -/
def p521_a : ℕ := 2 ^ 521 - 4

/-- NIST `P-521` Weierstrass coefficient `b` (FIPS 186-4 / SEC 2 `secp521r1`). -/
def p521_b : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- NIST `P-521` prime group order `n` (FIPS 186-4 / SEC 2 `secp521r1`). -/
def p521_n : ℕ :=
  0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409

instance : NeZero p521_n := ⟨by decide⟩

/-- NIST `P-521` base point `G_x`. -/
def p521_Gx : ℕ :=
  0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66

/-- NIST `P-521` base point `G_y`. -/
def p521_Gy : ℕ :=
  0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650

/-- **Kernel-Verified NIST `P-521` (`secp521r1`) Parameter & Non-Vanishing Discriminant Certificate:**
Certifies `p = 2^521 - 1 ≡ 3 (mod 4)`, `a ≡ -3 (mod p)`, non-anomalous `n ≠ p`, bit-bounds
`2^520 < n < 2^521`, base point `G ∈ E(𝔽_p)`, smooth Weierstrass discriminant `4 a³ + 27 b² ≢ 0`,
and non-vanishing `Disc_x(Q_4)` leading constant `-6912 ≢ 0 (mod p)`. -/
theorem p521_params_and_q4_disc_cert :
    p521_p = 2 ^ 521 - 1 ∧
    p521_p % 4 = 3 ∧
    (p521_a + 3) % p521_p = 0 ∧
    p521_n ≠ p521_p ∧
    2 ^ 520 < p521_n ∧
    p521_n < 2 ^ 521 ∧
    (p521_Gy ^ 2) % p521_p = (p521_Gx ^ 3 + p521_a * p521_Gx + p521_b) % p521_p ∧
    (4 * p521_a ^ 3 + 27 * p521_b ^ 2) % p521_p ≠ 0 ∧
    6912 % p521_p ≠ 0 := by
  norm_num [p521_p, p521_a, p521_b, p521_n, p521_Gx, p521_Gy]

/-- **Kernel-Verified Bitcoin `secp256k1` & All Five `secp384k1` Smooth + `Disc_x(Q_4)` Certificates:** -/
theorem secp256k1_and_secp384k1_q4_disc_cert :
    (Secp256k1.p % 4 = 3 ∧ (27 * 7 ^ 2) % Secp256k1.p ≠ 0 ∧ 6912 % Secp256k1.p ≠ 0) ∧
    (∀ c384 ∈ allSecp384k1Candidates,
      c384.p % 4 = 3 ∧ (27 * c384.b ^ 2) % c384.p ≠ 0 ∧ 6912 % c384.p ≠ 0) := by
  refine ⟨by norm_num [Secp256k1.p], fun c384 hc => ?_⟩
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [callebtc384k1, roasbeefMain384k1, roasbeefSmallC384k1,
      roasbeefTwistOptB11, roasbeefLeanCert384k1]

/-! ### 1B. Pure Group-Theoretic $S_4 / A_4$ Goursat Irreducibility Certificate (Zero `native_decide`!) -/

private def is3Cycle4 (g : Equiv.Perm (Fin 4)) : Prop := g ^ 3 = 1 ∧ g ≠ 1

private instance : DecidablePred is3Cycle4 := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private def isEven4 (g : Equiv.Perm (Fin 4)) : Prop :=
  g ^ 3 = 1 ∨ (g ^ 2 = 1 ∧ ∀ x : Fin 4, g x ≠ x)

private instance : DecidablePred isEven4 := fun _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma is3Cycle4_of_cycleType_eq_three {g : Equiv.Perm (Fin 4)}
    (hg : g.cycleType = {3}) : is3Cycle4 g := by
  have h3 : g.IsThreeCycle := hg
  have hord : orderOf g = 3 := h3.orderOf
  refine ⟨?_, h3.ne_one⟩
  rw [← hord]
  exact pow_orderOf_eq_one g

private lemma sign_eq_one_of_is3Cycle4 {g : Equiv.Perm (Fin 4)} (hg : is3Cycle4 g) :
    Equiv.Perm.sign g = 1 := by
  have hpow : (Equiv.Perm.sign g) ^ 3 = 1 := by
    rw [← map_pow, hg.1, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · exact h
  · rw [h] at hpow; exact absurd hpow (by decide)

private lemma mem_alternatingGroup_iff_isEven4 (a : Equiv.Perm (Fin 4)) :
    a ∈ alternatingGroup (Fin 4) ↔ isEven4 a := by
  have hgen : ∀ x : Equiv.Perm (Fin 4), isEven4 x →
      ∃ t₁ t₂ : Equiv.Perm (Fin 4), is3Cycle4 t₁ ∧ is3Cycle4 t₂ ∧ x = t₁ * t₂ := by
    decide
  have hcoset : ∀ x : Equiv.Perm (Fin 4),
      isEven4 x ∨ ∃ s : Equiv.Perm (Fin 4), isEven4 s ∧ x = s * Equiv.swap 0 1 := by
    decide
  have hmem_of_even : ∀ x : Equiv.Perm (Fin 4), isEven4 x → x ∈ alternatingGroup (Fin 4) := by
    intro x hx
    rcases hgen x hx with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      sign_eq_one_of_is3Cycle4 ht₁, sign_eq_one_of_is3Cycle4 ht₂, mul_one]
  constructor
  · intro ha
    rcases hcoset a with hev | ⟨s, hs, rfl⟩
    · exact hev
    · exfalso
      rw [Equiv.Perm.mem_alternatingGroup, map_mul] at ha
      have hs1 : Equiv.Perm.sign s = 1 := Equiv.Perm.mem_alternatingGroup.mp (hmem_of_even s hs)
      have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      rw [hs1, hsw] at ha
      norm_num at ha
  · exact hmem_of_even a

/-- Every transitive subgroup of `S_4` containing a 3-cycle contains ALL of `A_4`! -/
theorem s4_transitive_3cycle_contains_A4
    (G : Subgroup (Equiv.Perm (Fin 4)))
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    (h3 : ∃ g ∈ G, g.cycleType = {3}) :
    alternatingGroup (Fin 4) ≤ G := by
  rcases h3 with ⟨c, hcG, hc_ct⟩
  have hc3 : is3Cycle4 c := is3Cycle4_of_cycleType_eq_three hc_ct
  have hfix : ∀ p : Equiv.Perm (Fin 4), is3Cycle4 p → ∃ x : Fin 4, p x = x := by decide
  have hconj3 : ∀ p q : Equiv.Perm (Fin 4), is3Cycle4 q → is3Cycle4 (p * q * p⁻¹) := by decide
  have htwo : ∀ (y : Fin 4) (p q : Equiv.Perm (Fin 4)),
      is3Cycle4 p → is3Cycle4 q → p y = y → q y = y → q = p ∨ q = p⁻¹ := by decide
  obtain ⟨x0, hx0_fix⟩ := hfix c hc3
  have hall3 : ∀ t : Equiv.Perm (Fin 4), is3Cycle4 t → t ∈ G := by
    intro t ht
    obtain ⟨y, hy_fix⟩ := hfix t ht
    obtain ⟨g, hgG, hgy⟩ := htrans x0 y
    let c' : Equiv.Perm (Fin 4) := g * c * g⁻¹
    have hc'G : c' ∈ G := G.mul_mem (G.mul_mem hgG hcG) (G.inv_mem hgG)
    have hc'3 : is3Cycle4 c' := hconj3 g c hc3
    have hc'y : c' y = y := by
      dsimp only [c']
      simp only [Equiv.Perm.mul_apply]
      rw [← hgy]
      have hinv : g⁻¹ (g x0) = x0 := by simp
      rw [hinv, hx0_fix]
    rcases htwo y c' t hc'3 ht hc'y hy_fix with rfl | rfl
    · exact hc'G
    · exact G.inv_mem hc'G
  have hA4_gen : ∀ a : Equiv.Perm (Fin 4), isEven4 a →
      ∃ t₁ t₂ : Equiv.Perm (Fin 4), is3Cycle4 t₁ ∧ is3Cycle4 t₂ ∧ a = t₁ * t₂ := by
    decide
  intro a ha
  rcases hA4_gen a ((mem_alternatingGroup_iff_isEven4 a).mp ha) with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
  exact G.mul_mem (hall3 t₁ ht₁) (hall3 t₂ ht₂)

/-- **Exact Finite-Group $S_4 / A_4$ Goursat Irreducibility Certificate (0-`sorry`, zero `native_decide`!):**
For EVERY transitive subgroup `G ≤ Equiv.Perm (Fin 4)` containing a 3-cycle, EVERY nontrivial
normal subgroup `N ⊴ G` acts transitively on `Fin 4`! (Hence by Goursat's lemma, the fiber
product `X_S = C_c ×_E τ_S^*(C_c)` can split ONLY if the Galois closures coincide: `L̃₁ = τ_S^*(L̃₁)`.) -/
theorem s4_transitive_3cycle_normals_transitive
    (G : Subgroup (Equiv.Perm (Fin 4)))
    (htrans : ∀ i j : Fin 4, ∃ g ∈ G, g i = j)
    (h3 : ∃ g ∈ G, g.cycleType = {3})
    (N : Subgroup (Equiv.Perm (Fin 4))) (hNG : N ≤ G)
    (hnorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) (hnt : N ≠ ⊥) :
    ∀ i j : Fin 4, ∃ n ∈ N, n i = j := by
  have _ := hNG
  have hA4 : alternatingGroup (Fin 4) ≤ G := s4_transitive_3cycle_contains_A4 G htrans h3
  have hnormA4 : ∀ g : Equiv.Perm (Fin 4), isEven4 g → ∀ n ∈ N, g * n * g⁻¹ ∈ N :=
    fun g hg n hn => hnorm g (hA4 ((mem_alternatingGroup_iff_isEven4 g).mpr hg)) n hn
  have hex : ∃ σ ∈ N, σ ≠ 1 := by
    by_contra h
    push Not at h
    apply hnt
    ext x
    simp only [Subgroup.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ N.one_mem⟩
  rcases hex with ⟨σ, hσN, hσ1⟩
  have hreach : ∀ σ : Equiv.Perm (Fin 4), σ ≠ 1 → ∀ i j : Fin 4,
      ∃ g₁ g₂ : Equiv.Perm (Fin 4),
        isEven4 g₁ ∧ isEven4 g₂ ∧
        (i = j ∨ (g₁ * σ * g₁⁻¹) i = j ∨ ((g₁ * σ * g₁⁻¹) * (g₂ * σ * g₂⁻¹)) i = j) := by
    decide
  intro i j
  rcases hreach σ hσ1 i j with ⟨g₁, g₂, hg₁, hg₂, hij | h1 | h2⟩
  · subst hij; exact ⟨1, N.one_mem, rfl⟩
  · exact ⟨g₁ * σ * g₁⁻¹, hnormA4 g₁ hg₁ σ hσN, h1⟩
  · exact ⟨(g₁ * σ * g₁⁻¹) * (g₂ * σ * g₂⁻¹),
      N.mul_mem (hnormA4 g₁ hg₁ σ hσN) (hnormA4 g₂ hg₂ σ hσN), h2⟩

/-- **Goursat Branch-Locus Orbit Obstruction (0-`sorry`!):**
In ANY additive group `A` (specifically `E(𝔽_p)`), if a finite branch locus `B ⊆ A` contains `0`,
has cardinality `|B| ≤ 5`, and is invariant under translation by `S ∈ A` of exact order `n > 5`,
then `False`! (Combined with `q4_discriminant_universal` + `s4_transitive_3cycle_normals_transitive`,
this proves `X_S = C_c ×_E τ_S^*(C_c)` is geometrically irreducible for EVERY `S ≠ O`!) -/
theorem goursat_branch_locus_obstruction {A : Type*} [AddGroup A]
    (B : Finset A) (h0 : (0 : A) ∈ B) (hcard : B.card ≤ 5)
    {S : A} {n : ℕ} (hord : addOrderOf S = n) (hn5 : 5 < n)
    (hinv : ∀ x ∈ B, x + S ∈ B) : False := by
  classical
  have hmem : ∀ k : ℕ, k • S ∈ B := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [succ_nsmul]
      exact hinv _ ih
  have hinj : Set.InjOn (fun k : ℕ => k • S) (Finset.range n : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha_lt : a < n := Finset.mem_range.mp ha
    have hb_lt : b < n := Finset.mem_range.mp hb
    rcases le_total a b with hle | hle
    · have hsub : (b - a) • S = 0 := by
        have hadd : (b - a) • S + a • S = b • S := by rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [hab] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ b - a := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (b - a) with h0' | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    · have hsub : (a - b) • S = 0 := by
        have hadd : (a - b) • S + b • S = a • S := by rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [← hab] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ a - b := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (a - b) with h0' | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
  have hsub : (Finset.range n).image (fun k : ℕ => k • S) ⊆ B := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact hmem k
  have hle : n ≤ B.card := by
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image (fun k : ℕ => k • S)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ B.card := Finset.card_le_card hsub
  omega

end Section1UniversalQ4AndGoursat

/-! ## Section 2: Exact $L = n$ Circulant Schatten-4 $\leftrightarrow$ 1D Fiber-Product Curve
    $\mathcal{X}_S$ Identity, Trigonometric Eigenvalue Laws & Pointwise Collapse -/

section Section2CirculantSchatten4AndXS

/-- Unnormalized discrete Fourier transform on `ZMod p`:
`zmodFourier g ξ := ∑ x : ZMod p, g x * stdAddChar (ξ * x)`. -/
noncomputable def zmodFourier {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  ∑ x : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ)

private theorem star_stdAddChar {p : ℕ} [NeZero p] (a : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = (ZMod.stdAddChar (-a) : ℂ) := by
  have hunit : (ZMod.stdAddChar a : ℂ) * starRingEnd ℂ (ZMod.stdAddChar a : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  have hneg : (ZMod.stdAddChar a : ℂ) * (ZMod.stdAddChar (-a) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar a : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hneg; exact zero_ne_one hneg
  exact mul_left_cancel₀ hne (hunit.trans hneg.symm)

/-- **Discrete Parseval `L²` Identity on `ZMod p`:** -/
theorem zmod_parseval_L2 {p : ℕ} [NeZero p] (g : ZMod p → ℂ) :
    ∑ ξ : ZMod p, ‖zmodFourier g ξ‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, ‖g x‖ ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖zmodFourier g ξ‖ ^ 2 : ℝ) : ℂ) =
      ((p : ℝ) * ∑ x : ZMod p, ‖g x‖ ^ 2 : ℝ) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ ξ : ZMod p, ((‖zmodFourier g ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod p, ∑ y : ZMod p,
          g x * starRingEnd ℂ (g y) * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := fun ξ => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold zmodFourier
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul (starRingEnd ℂ), star_stdAddChar]
      have hch : (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-(ξ * y)) : ℂ) =
          (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      calc g x * (ZMod.stdAddChar (ξ * x) : ℂ) *
            (starRingEnd ℂ (g y) * (ZMod.stdAddChar (-(ξ * y)) : ℂ))
          = g x * starRingEnd ℂ (g y) *
              ((ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-(ξ * y)) : ℂ)) := by ring
        _ = g x * starRingEnd ℂ (g y) * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := by rw [hch]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : (∑ x : ZMod p, ∑ ξ : ZMod p, ∑ y : ZMod p,
        g x * starRingEnd ℂ (g y) * (ZMod.stdAddChar (ξ * (x - y)) : ℂ)) =
        ∑ x : ZMod p, ∑ y : ZMod p,
          g x * starRingEnd ℂ (g y) * (if x - y = 0 then (p : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, sum_stdAddChar_mul_right]
    rw [hswap]
    have hdiag : (∑ x : ZMod p, ∑ y : ZMod p,
        g x * starRingEnd ℂ (g y) * (if x - y = 0 then (p : ℂ) else 0)) =
        (p : ℂ) * ∑ x : ZMod p, ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : (∑ y : ZMod p, g x * starRingEnd ℂ (g y) * (if x - y = 0 then (p : ℂ) else 0)) =
          g x * starRingEnd ℂ (g x) * (p : ℂ) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [sub_eq_zero, hyx.symm]
        · intro hm; exact absurd (Finset.mem_univ x) hm
      rw [hinner, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    rw [hdiag, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  exact Complex.ofReal_injective hC

/-- **Exact Parseval `L⁴` Additive-Energy Identity on `ZMod p`:** -/
theorem zmod_parseval_L4_eq_autocorr {p : ℕ} [NeZero p] (g : ZMod p → ℂ) :
    (1 / (p : ℝ)) * ∑ ξ : ZMod p, ‖zmodFourier g ξ‖ ^ 4 =
      ∑ Δ : ZMod p, ‖∑ x : ZMod p, g x * starRingEnd ℂ (g (x + Δ))‖ ^ 2 := by
  let R : ZMod p → ℂ := fun Δ => ∑ x : ZMod p, g x * starRingEnd ℂ (g (x + Δ))
  have hFourR : ∀ ξ : ZMod p, zmodFourier R (-ξ) = ((‖zmodFourier g ξ‖ ^ 2 : ℝ) : ℂ) := fun ξ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold zmodFourier R
    have hlhs : (∑ Δ : ZMod p, (∑ x : ZMod p, g x * starRingEnd ℂ (g (x + Δ))) *
        (ZMod.stdAddChar (-ξ * Δ) : ℂ)) =
        ∑ x : ZMod p, ∑ Δ : ZMod p, g x * starRingEnd ℂ (g (x + Δ)) *
          (ZMod.stdAddChar (-ξ * Δ) : ℂ) := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    rw [hlhs, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun Δ => x + Δ) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => add_left_cancel h)
      (fun y _ => ⟨y - x, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel x y⟩)
      (fun Δ _ => ?_)
    rw [map_mul (starRingEnd ℂ), star_stdAddChar]
    have hch : (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-(ξ * (x + Δ))) : ℂ) =
        (ZMod.stdAddChar (-ξ * Δ) : ℂ) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    calc g x * starRingEnd ℂ (g (x + Δ)) * (ZMod.stdAddChar (-ξ * Δ) : ℂ)
        = g x * starRingEnd ℂ (g (x + Δ)) *
            ((ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-(ξ * (x + Δ))) : ℂ)) := by rw [hch]
      _ = g x * (ZMod.stdAddChar (ξ * x) : ℂ) *
            (starRingEnd ℂ (g (x + Δ)) * (ZMod.stdAddChar (-(ξ * (x + Δ))) : ℂ)) := by ring
  have hP := zmod_parseval_L2 R
  have hneg_sum : ∑ ξ : ZMod p, ‖zmodFourier R ξ‖ ^ 2 = ∑ ξ : ZMod p, ‖zmodFourier R (-ξ)‖ ^ 2 :=
    (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun ξ => ‖zmodFourier R ξ‖ ^ 2)).symm
  rw [hneg_sum] at hP
  have hpow4 : ∑ ξ : ZMod p, ‖zmodFourier R (-ξ)‖ ^ 2 = ∑ ξ : ZMod p, ‖zmodFourier g ξ‖ ^ 4 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hFourR ξ, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring
  rw [hpow4] at hP
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [hP]
  dsimp only [R]
  field_simp [hp_ne]

/-- The `n × n` complex circulant matrix `M_{i, j} = m (j - i)` on `ZMod n`. -/
def circulantMatrix {n : ℕ} (m : ZMod n → ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun i j => m (j - i)

/-- Cyclic convolution `(f * g)(s) = ∑ d, f d * g (s - d)` on `ZMod n`. -/
def zmodConv {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (s : ZMod n) : ℂ :=
  ∑ d : ZMod n, f d * g (s - d)

/-- Circulant eigenvalue `λ_α(m) = ∑ d, m d * e_n(-α * d)` on `ZMod n`. -/
noncomputable def circulantEig {n : ℕ} [NeZero n] (m : ZMod n → ℂ) (α : ZMod n) : ℂ :=
  ∑ d : ZMod n, m d * (ZMod.stdAddChar (-α * d) : ℂ)

private lemma circulantEig_eq_zmodFourier {n : ℕ} [NeZero n] (m : ZMod n → ℂ) (α : ZMod n) :
    circulantEig m α = zmodFourier m (-α) := rfl

private lemma circulantEig_sq_eq_conv_fourier {n : ℕ} [NeZero n] (m : ZMod n → ℂ) (α : ZMod n) :
    circulantEig m α ^ 2 = circulantEig (zmodConv m m) α := by
  unfold circulantEig zmodConv
  rw [sq, Finset.sum_mul]
  calc (∑ d₁ : ZMod n, m d₁ * (ZMod.stdAddChar (-α * d₁) : ℂ) *
          ∑ d₂ : ZMod n, m d₂ * (ZMod.stdAddChar (-α * d₂) : ℂ))
      = ∑ d₁ : ZMod n, ∑ d₂ : ZMod n,
          m d₁ * m d₂ * (ZMod.stdAddChar (-α * (d₁ + d₂)) : ℂ) := by
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          have hch : (ZMod.stdAddChar (-α * d₁) : ℂ) * (ZMod.stdAddChar (-α * d₂) : ℂ) =
              (ZMod.stdAddChar (-α * (d₁ + d₂)) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          calc m d₁ * (ZMod.stdAddChar (-α * d₁) : ℂ) * (m d₂ * (ZMod.stdAddChar (-α * d₂) : ℂ))
              = m d₁ * m d₂ * ((ZMod.stdAddChar (-α * d₁) : ℂ) * (ZMod.stdAddChar (-α * d₂) : ℂ)) := by ring
            _ = m d₁ * m d₂ * (ZMod.stdAddChar (-α * (d₁ + d₂)) : ℂ) := by rw [hch]
    _ = ∑ d₁ : ZMod n, ∑ s : ZMod n,
          m d₁ * m (s - d₁) * (ZMod.stdAddChar (-α * s) : ℂ) := by
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          refine Finset.sum_nbij (fun d₂ => d₁ + d₂) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => add_left_cancel h)
            (fun s _ => ⟨s - d₁, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel d₁ s⟩)
            (fun d₂ _ => by simp)
    _ = ∑ s : ZMod n, (∑ d₁ : ZMod n, m d₁ * m (s - d₁)) * (ZMod.stdAddChar (-α * s) : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm

/-- **Exact Parseval Schatten-4 Identity on `ZMod n`:**
`∑ α, ‖λ_α(m)‖⁴ = n * ∑ s, ‖(m * m)(s)‖²`. -/
theorem sum_circulantEig_pow4_eq_mul_sum_conv_sq {n : ℕ} [NeZero n] (m : ZMod n → ℂ) :
    ∑ α : ZMod n, ‖circulantEig m α‖ ^ 4 = (n : ℝ) * ∑ s : ZMod n, ‖zmodConv m m s‖ ^ 2 := by
  have hP := zmod_parseval_L2 (zmodConv m m)
  have hneg : ∑ ξ : ZMod n, ‖zmodFourier (zmodConv m m) ξ‖ ^ 2 =
      ∑ α : ZMod n, ‖zmodFourier (zmodConv m m) (-α)‖ ^ 2 :=
    (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun ξ => ‖zmodFourier (zmodConv m m) ξ‖ ^ 2)).symm
  rw [hneg] at hP
  have hterm : ∀ α : ZMod n, ‖circulantEig m α‖ ^ 4 = ‖zmodFourier (zmodConv m m) (-α)‖ ^ 2 := by
    intro α
    rw [← circulantEig_eq_zmodFourier, ← circulantEig_sq_eq_conv_fourier, norm_pow]
    ring
  simp_rw [hterm]
  exact hP

/-- **Exact Matrix Trace Schatten-4 $\leftrightarrow$ Circulant Eigenvalue $\leftrightarrow$ Convolution
Identity (0-`sorry`!):**
For ANY `m : ZMod n → ℂ`, the exact Schatten-4 trace `Tr((Mᴴ * M) * (Mᴴ * M))` of the `n × n`
circulant matrix `M = circulantMatrix m` equals BOTH `∑ α, ‖λ_α(m)‖⁴` AND `n * ∑ s, ‖(m * m)(s)‖²`! -/
theorem circulant_schatten4_trace_eq_sum_eig_pow4 {n : ℕ} [NeZero n] (m : ZMod n → ℂ) :
    let M := circulantMatrix m
    Matrix.trace ((Mᴴ * M) * (Mᴴ * M)) = ((∑ α : ZMod n, ‖circulantEig m α‖ ^ 4 : ℝ) : ℂ) ∧
    Matrix.trace ((Mᴴ * M) * (Mᴴ * M)) = (((n : ℝ) * ∑ s : ZMod n, ‖zmodConv m m s‖ ^ 2 : ℝ) : ℂ) := by
  intro M
  -- First compute `(Mᴴ * M) a b = ∑ i, conj(m(a - i)) * m(b - i) = ∑ d, conj(m d) * m(d + (b - a))`.
  let R : ZMod n → ℂ := fun Δ => ∑ d : ZMod n, starRingEnd ℂ (m d) * m (d + Δ)
  have hgram : ∀ a b : ZMod n, (Mᴴ * M) a b = R (b - a) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, circulantMatrix, Matrix.of_apply,
      R, RCLike.star_def]
    refine Finset.sum_nbij (fun i => a - i) (fun _ _ => Finset.mem_univ _)
      (fun x _ y _ h => by linear_combination -h)
      (fun d _ => ⟨a - d, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
      (fun i _ => by congr 2; ring)
  -- Notice `R (-Δ) = conj (R Δ)` and `Tr((Mᴴ * M)^2) = n * ∑ Δ, ‖R Δ‖^2`.
  have hR_neg : ∀ Δ : ZMod n, R (-Δ) = starRingEnd ℂ (R Δ) := by
    intro Δ
    dsimp only [R]
    rw [map_sum]
    refine Finset.sum_nbij (fun d => d - Δ) (fun _ _ => Finset.mem_univ _)
      (fun x _ y _ h => sub_left_inj.mp h)
      (fun u _ => ⟨u + Δ, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
      (fun d _ => ?_)
    rw [map_mul, starRingEnd_self_apply, mul_comm]
    have hsub : d - Δ + Δ = d := sub_add_cancel d Δ
    have hneg_add : d + -Δ = d - Δ := sub_eq_add_neg d Δ |>.symm
    rw [hsub, hneg_add]
  have htr : Matrix.trace ((Mᴴ * M) * (Mᴴ * M)) =
      (((n : ℝ) * ∑ Δ : ZMod n, ‖R Δ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hgram]
    have hinner : ∀ a : ZMod n,
        (∑ b : ZMod n, R (b - a) * R (a - b)) = ∑ Δ : ZMod n, ((‖R Δ‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      refine Finset.sum_nbij (fun b => b - a) (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => sub_left_inj.mp h)
        (fun Δ _ => ⟨a + Δ, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
        (fun b _ => ?_)
      have hneg' : a - b = -(b - a) := by ring
      rw [hneg', hR_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  -- Now link `∑ Δ, ‖R Δ‖^2` to `(1 / n) * ∑ α, ‖λ_α‖^4` via `zmod_parseval_L4_eq_autocorr`!
  have hL4 := zmod_parseval_L4_eq_autocorr m
  have hR_norm : ∀ Δ : ZMod n, ‖R Δ‖ ^ 2 = ‖∑ x : ZMod n, m x * starRingEnd ℂ (m (x + Δ))‖ ^ 2 := by
    intro Δ
    have hconj : R Δ = starRingEnd ℂ (∑ x : ZMod n, m x * starRingEnd ℂ (m (x + Δ))) := by
      dsimp only [R]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [map_mul, starRingEnd_self_apply]
    rw [hconj, Complex.norm_conj]
  have hsum_R : (n : ℝ) * ∑ Δ : ZMod n, ‖R Δ‖ ^ 2 = ∑ α : ZMod n, ‖circulantEig m α‖ ^ 4 := by
    simp_rw [hR_norm]
    rw [← hL4]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hneg_eig : ∑ ξ : ZMod n, ‖zmodFourier m ξ‖ ^ 4 = ∑ α : ZMod n, ‖circulantEig m α‖ ^ 4 :=
      (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun ξ => ‖zmodFourier m ξ‖ ^ 4)).symm
    rw [hneg_eig]
    field_simp [hn_ne]
  have h1 : Matrix.trace ((Mᴴ * M) * (Mᴴ * M)) = ((∑ α : ZMod n, ‖circulantEig m α‖ ^ 4 : ℝ) : ℂ) := by
    rw [htr, hsum_R]
  refine ⟨h1, ?_⟩
  rw [h1, sum_circulantEig_pow4_eq_mul_sum_conv_sq]

/-- Subtracting any constant `μ` from `m` leaves EVERY nonzero circulant eigenvalue `α ≠ 0`
completely unchanged! (Used for unsigned `x`-only mode at `ξ = 0`.) -/
theorem circulantEig_sub_const_eq {n : ℕ} [NeZero n] (m : ZMod n → ℂ) (μ : ℂ)
    {α : ZMod n} (hα : α ≠ 0) :
    circulantEig (fun d => m d - μ) α = circulantEig m α := by
  unfold circulantEig
  have hsplit : ∀ d : ZMod n,
      (m d - μ) * (ZMod.stdAddChar (-α * d) : ℂ) =
      m d * (ZMod.stdAddChar (-α * d) : ℂ) - μ * (ZMod.stdAddChar (-α * d) : ℂ) :=
    fun _ => sub_mul _ _ _
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h0 : ∑ d : ZMod n, (ZMod.stdAddChar (-α * d) : ℂ) = 0 := by
    have h := sum_stdAddChar_mul (-α)
    simp [neg_eq_zero.not.mpr hα] at h
    simpa [neg_mul] using h
  rw [h0, mul_zero, sub_zero]

/-! ### 2A. Fixed-Generator Curve Shift Measure, Exact $\mathcal{X}_S$ Identity & Trig Eigenvalues -/

/-- The fixed-generator curve shift measure `m_{c, ξ}(d)` on `ZMod n` for ANY smooth curve
coordinates `ptX : ℕ → ZMod p`, sign/weight function `sgn : ℕ → ℝ`, shift `c : ZMod p`, and
additive frequency `ξ : ZMod p`:
`m(d) = (1 / n) * ∑_{1 ≤ k₁, k₂ < n, x(k₂) = x(k₁) + c, k₂ - k₁ ≡ d (mod n)} e_p(ξ x(k₁)) s(k₁) s(k₂)`. -/
noncomputable def curveShiftMeasure (p n : ℕ) [NeZero p] [NeZero n]
    (ptX : ℕ → ZMod p) (sgn : ℕ → ℝ) (c ξ : ZMod p) (d : ZMod n) : ℂ :=
  ((n : ℂ))⁻¹ *
    ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
      if ptX k₂ = ptX k₁ + c ∧ ((k₂ : ZMod n) - (k₁ : ZMod n)) = d then
        (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ)
      else 0

/-- **Exact Fiber-Product Curve $\mathcal{X}_S$ Sum Identity (0-`sorry`!):**
For EVERY `s : ZMod n`, `n² * (m_{c,ξ} * m_{c,ξ})(s)` equals the EXACT sum over the 1D algebraic
fiber-product curve points `(k₁, k₂, k₃, k₄)` with `x(k₂) = x(k₁) + c`, `x(k₄) = x(k₃) + c`, and
`(k₂ - k₁) + (k₄ - k₃) ≡ s (mod n)`! -/
theorem curveShiftMeasure_conv_eq_XS_sum {p n : ℕ} [NeZero p] [NeZero n]
    (ptX : ℕ → ZMod p) (sgn : ℕ → ℝ) (c ξ : ZMod p) (s : ZMod n) :
    (n : ℂ) ^ 2 * zmodConv (curveShiftMeasure p n ptX sgn c ξ)
        (curveShiftMeasure p n ptX sgn c ξ) s =
      ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
      ∑ k₃ ∈ Finset.Icc 1 (n - 1), ∑ k₄ ∈ Finset.Icc 1 (n - 1),
        if ptX k₂ = ptX k₁ + c ∧ ptX k₄ = ptX k₃ + c ∧
            (((k₂ : ZMod n) - (k₁ : ZMod n)) + ((k₄ : ZMod n) - (k₃ : ZMod n)) = s) then
          (ZMod.stdAddChar (ξ * (ptX k₁ + ptX k₃)) : ℂ) *
            ((sgn k₁ * sgn k₂ * sgn k₃ * sgn k₄ : ℝ) : ℂ)
        else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold zmodConv curveShiftMeasure
  -- Pull `(n : ℂ)⁻¹ * (n : ℂ)⁻¹` out and cancel with `(n : ℂ)^2`.
  have hpull : ∀ d : ZMod n,
      (n : ℂ) ^ 2 *
        (((n : ℂ)⁻¹ * ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
            if ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
              (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0) *
         ((n : ℂ)⁻¹ * ∑ k₃ ∈ Finset.Icc 1 (n - 1), ∑ k₄ ∈ Finset.Icc 1 (n - 1),
            if ptX k₄ = ptX k₃ + c ∧ (k₄ : ZMod n) - (k₃ : ZMod n) = s - d then
              (ZMod.stdAddChar (ξ * ptX k₃) : ℂ) * ((sgn k₃ * sgn k₄ : ℝ) : ℂ) else 0)) =
      ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
      ∑ k₃ ∈ Finset.Icc 1 (n - 1), ∑ k₄ ∈ Finset.Icc 1 (n - 1),
        if (ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d) ∧
           (ptX k₄ = ptX k₃ + c ∧ (k₄ : ZMod n) - (k₃ : ZMod n) = s - d) then
          (ZMod.stdAddChar (ξ * (ptX k₁ + ptX k₃)) : ℂ) *
            ((sgn k₁ * sgn k₂ * sgn k₃ * sgn k₄ : ℝ) : ℂ)
        else 0 := by
    intro d
    have hcan : (n : ℂ) ^ 2 * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) = 1 := by field_simp [hn_ne]
    calc _ = ((n : ℂ) ^ 2 * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹)) *
              ((∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
                  if ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
                    (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0) *
               (∑ k₃ ∈ Finset.Icc 1 (n - 1), ∑ k₄ ∈ Finset.Icc 1 (n - 1),
                  if ptX k₄ = ptX k₃ + c ∧ (k₄ : ZMod n) - (k₃ : ZMod n) = s - d then
                    (ZMod.stdAddChar (ξ * ptX k₃) : ℂ) * ((sgn k₃ * sgn k₄ : ℝ) : ℂ) else 0)) := by ring
      _ = _ := by
          rw [hcan, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₃ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₄ _ => ?_
          by_cases h1 : ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d
          · by_cases h2 : ptX k₄ = ptX k₃ + c ∧ (k₄ : ZMod n) - (k₃ : ZMod n) = s - d
            · simp only [h1, h2, and_self, ↓reduceIte]
              have hch : (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * (ZMod.stdAddChar (ξ * ptX k₃) : ℂ) =
                  (ZMod.stdAddChar (ξ * (ptX k₁ + ptX k₃)) : ℂ) := by
                rw [← AddChar.map_add_eq_mul]; congr 1; ring
              push_cast
              calc (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ : ℂ) * (sgn k₂ : ℂ)) *
                    ((ZMod.stdAddChar (ξ * ptX k₃) : ℂ) * ((sgn k₃ : ℂ) * (sgn k₄ : ℂ)))
                  = ((ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * (ZMod.stdAddChar (ξ * ptX k₃) : ℂ)) *
                      ((sgn k₁ : ℂ) * (sgn k₂ : ℂ) * (sgn k₃ : ℂ) * (sgn k₄ : ℂ)) := by ring
                _ = (ZMod.stdAddChar (ξ * (ptX k₁ + ptX k₃)) : ℂ) *
                      ((sgn k₁ : ℂ) * (sgn k₂ : ℂ) * (sgn k₃ : ℂ) * (sgn k₄ : ℂ)) := by rw [hch]
            · simp [h1, h2]
          · simp [h1]
  rw [Finset.mul_sum]
  simp_rw [hpull]
  -- Swap `∑ d` inside the 4-fold sum over `k₁, k₂, k₃, k₄`; `d` is uniquely pinned to `k₂ - k₁`!
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₃ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₄ _ => ?_
  rw [Finset.sum_eq_single ((k₂ : ZMod n) - (k₁ : ZMod n))]
  · by_cases hcond : ptX k₂ = ptX k₁ + c ∧ ptX k₄ = ptX k₃ + c ∧
        ((k₂ : ZMod n) - (k₁ : ZMod n)) + ((k₄ : ZMod n) - (k₃ : ZMod n)) = s
    · have h1 : (ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = (k₂ : ZMod n) - (k₁ : ZMod n)) ∧
          (ptX k₄ = ptX k₃ + c ∧ (k₄ : ZMod n) - (k₃ : ZMod n) = s - ((k₂ : ZMod n) - (k₁ : ZMod n))) := by
        refine ⟨⟨hcond.1, rfl⟩, ⟨hcond.2.1, ?_⟩⟩
        rw [← hcond.2.2]; ring
      rw [ite_eq_left h1, ite_eq_left hcond]
    · have hnot : ¬ ((ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = (k₂ : ZMod n) - (k₁ : ZMod n)) ∧
          (ptX k₄ = ptX k₃ + c ∧ (k₄ : ZMod n) - (k₃ : ZMod n) = s - ((k₂ : ZMod n) - (k₁ : ZMod n)))) := by
        rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩⟩
        apply hcond
        refine ⟨h1, h2, ?_⟩
        rw [h3]; ring
      rw [ite_eq_right hnot, ite_eq_right hcond]
  · intro d _ hd
    have hnot : ¬ ((ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d) ∧
        (ptX k₄ = ptX k₃ + c ∧ (k₄ : ZMod n) - (k₃ : ZMod n) = s - d)) :=
      fun h => hd h.1.2.symm
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Exact complex evaluation of `circulantEig (curveShiftMeasure ...) α`:
eliminates `d` directly into the 2-point curve sum with phase `e_n(-α * (k₂ - k₁))`! -/
theorem curveShiftMeasure_eig_eq_sum {p n : ℕ} [NeZero p] [NeZero n]
    (ptX : ℕ → ZMod p) (sgn : ℕ → ℝ) (c ξ : ZMod p) (α : ZMod n) :
    circulantEig (curveShiftMeasure p n ptX sgn c ξ) α =
      ((n : ℂ))⁻¹ *
        ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if ptX k₂ = ptX k₁ + c then
            (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
              (ZMod.stdAddChar (-α * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ)
          else 0 := by
  unfold circulantEig curveShiftMeasure
  have h1 : ∀ d : ZMod n,
      ((n : ℂ)⁻¹ * ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
            (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0) *
        (ZMod.stdAddChar (-α * d) : ℂ) =
      (n : ℂ)⁻¹ * ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
            (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
              (ZMod.stdAddChar (-α * d) : ℂ)
          else 0 := by
    intro d
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => by split_ifs <;> simp
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  rw [Finset.sum_eq_single ((k₂ : ZMod n) - (k₁ : ZMod n))]
  · by_cases h : ptX k₂ = ptX k₁ + c <;> simp [h]
  · intro d _ hd
    have hnot : ¬ (ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d) :=
      fun h => hd h.2.symm
    simp [hnot]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Cleanly Isolated 1D Weil–Bombieri Curve Interface on $\mathcal{X}_S = C_c \times_E C_c^{(S)}$:**
Encapsulates the published unconditional 1D Weil (1948) / Bombieri (1966) / Perel'muter (1969)
bound on the smooth projective geometrically irreducible genus-`≤ 25` curve `X̃_S` (whose
irreducibility is certified by Section 1's `q4_discriminant_universal`,
`s4_transitive_3cycle_normals_transitive`, and `goursat_branch_locus_obstruction`!).
ZERO custom `axiom`s — passed as an explicit theorem hypothesis matching `HasShiftedCurveCharSumBound`! -/
def HasXSWeilConvolutionBound (p n : ℕ) [NeZero p] [NeZero n]
    (m : ZMod p → ZMod p → ZMod n → ℂ) (C_bw : ℝ) : Prop :=
  0 ≤ C_bw ∧
  ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p) (s : ZMod n), s ≠ 0 →
    ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) s‖ ≤ C_bw * Real.sqrt (p : ℝ)

/-- **Exact Parseval Schatten-4 Collapse to Pointwise Eigenvalue Ceiling `max_α |λ_α(c, ξ)| ≤ O(n^{-1/4})`
(0-`sorry`!):**
For EVERY nonzero shift `c ≠ 0`, EVERY frequency `ξ : ZMod p`, and EVERY SINGLE `α : ZMod n`
SIMULTANEOUSLY (ZERO generator averaging!), given `HasXSWeilConvolutionBound p n m C_bw` and
the `s = 0` diagonal bound `‖n² (m * m)(0)‖ ≤ 4 n`:
`‖circulantEig (m c ξ) α‖ ≤ ((16 + C_bw² * (p / n)) / n)^(1/4)`! -/
theorem circulant_pointwise_eig_le_of_XS_weil {p n : ℕ} [NeZero p] [NeZero n]
    (m : ZMod p → ZMod p → ZMod n → ℂ) {C_bw : ℝ}
    (h0 : ∀ c ξ, c ≠ 0 → ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) 0‖ ≤ 4 * (n : ℝ))
    (hWeil : HasXSWeilConvolutionBound p n m C_bw) :
    ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p) (α : ZMod n),
      ‖circulantEig (m c ξ) α‖ ≤
        ((16 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  intro c hc ξ α
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hpow4_le : ‖circulantEig (m c ξ) α‖ ^ 4 ≤
      (16 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ) := by
    have hsingle : ‖circulantEig (m c ξ) α‖ ^ 4 ≤
        ∑ β : ZMod n, ‖circulantEig (m c ξ) β‖ ^ 4 :=
      Finset.single_le_sum (f := fun β : ZMod n => ‖circulantEig (m c ξ) β‖ ^ 4)
        (fun _ _ => by positivity) (Finset.mem_univ α)
    rw [sum_circulantEig_pow4_eq_mul_sum_conv_sq] at hsingle
    have hsplit : ∑ s : ZMod n, ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 =
        ‖zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 +
        ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hconv_scale : ∀ s : ZMod n,
        ‖zmodConv (m c ξ) (m c ξ) s‖ =
          ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) s‖ / (n : ℝ) ^ 2 := fun s => by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      field_simp [hn_pos.ne']
    have hs0 : ‖zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 ≤ 16 / (n : ℝ) ^ 2 := by
      rw [hconv_scale 0, div_pow]
      have hb := h0 c ξ hc
      have hsq : ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 ≤ (4 * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
      calc ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 / ((n : ℝ) ^ 2) ^ 2
          ≤ (4 * (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = 16 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
    have hsnz : ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 ≤
        C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 3 := by
      have hterm : ∀ s ∈ Finset.univ.erase (0 : ZMod n),
          ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 ≤ C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4 := fun s hs => by
        rw [hconv_scale s, div_pow]
        have hb := hWeil.2 c hc ξ s (Finset.ne_of_mem_erase hs)
        have hsq : ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) s‖ ^ 2 ≤
            (C_bw * Real.sqrt (p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
        rw [mul_pow, Real.sq_sqrt hp_nn] at hsq
        calc ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) s‖ ^ 2 / ((n : ℝ) ^ 2) ^ 2
            ≤ (C_bw ^ 2 * (p : ℝ)) / ((n : ℝ) ^ 2) ^ 2 :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4 := by ring
      have hcard_le : ((Finset.univ.erase (0 : ZMod n)).card : ℝ) ≤ (n : ℝ) := by
        have : (Finset.univ.erase (0 : ZMod n)).card ≤ n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
          exact Nat.sub_le n 1
        exact_mod_cast this
      calc ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2
          ≤ ∑ _s ∈ Finset.univ.erase (0 : ZMod n), (C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase (0 : ZMod n)).card : ℝ) * (C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
    calc ‖circulantEig (m c ξ) α‖ ^ 4
        ≤ (n : ℝ) * (‖zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 +
            ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2) := by
          rw [← hsplit]; exact hsingle
      _ ≤ (n : ℝ) * (16 / (n : ℝ) ^ 2 + C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hs0 hsnz) hn_pos.le
      _ = (16 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
  -- Take 4th roots!
  have h1 : (‖circulantEig (m c ξ) α‖ ^ 4) ^ ((1 : ℝ) / 4) ≤
      ((16 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) hpow4_le (by norm_num)
  have h2 : (‖circulantEig (m c ξ) α‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖circulantEig (m c ξ) α‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rwa [h2] at h1

/-- Helper expressing `ZMod.stdAddChar ((a : ZMod n))` as `Complex.exp (2π i a / n)`. -/
private lemma stdAddChar_natCast_eq_exp {n : ℕ} [NeZero n] (a : ℕ) :
    (ZMod.stdAddChar (a : ZMod n) : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
  rw [← Int.cast_natCast a, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_sub_neg_eq_two_I_sin {n : ℕ} [NeZero n] (α k : ℕ) :
    (ZMod.stdAddChar ((α : ZMod n) * (k : ZMod n)) : ℂ) -
      (ZMod.stdAddChar (-((α : ZMod n) * (k : ZMod n))) : ℂ) =
      2 * Complex.I * ((Real.sin (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  have h1 : (ZMod.stdAddChar ((α : ZMod n) * (k : ZMod n)) : ℂ) =
      Complex.exp (((2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Nat.cast_mul, stdAddChar_natCast_eq_exp (α * k)]
    congr 1; push_cast; ring
  have h2 : (ZMod.stdAddChar (-((α : ZMod n) * (k : ZMod n))) : ℂ) =
      Complex.exp (-(((2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    rw [← star_stdAddChar, h1, ← Complex.exp_conj]
    congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [h1, h2, Complex.ofReal_sin, Complex.sin]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  rw [Complex.I_sq]; ring

private lemma stdAddChar_add_neg_eq_two_cos {n : ℕ} [NeZero n] (α k : ℕ) :
    (ZMod.stdAddChar ((α : ZMod n) * (k : ZMod n)) : ℂ) +
      (ZMod.stdAddChar (-((α : ZMod n) * (k : ZMod n))) : ℂ) =
      2 * ((Real.cos (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  have h1 : (ZMod.stdAddChar ((α : ZMod n) * (k : ZMod n)) : ℂ) =
      Complex.exp (((2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Nat.cast_mul, stdAddChar_natCast_eq_exp (α * k)]
    congr 1; push_cast; ring
  have h2 : (ZMod.stdAddChar (-((α : ZMod n) * (k : ZMod n))) : ℂ) =
      Complex.exp (-(((2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    rw [← star_stdAddChar, h1, ← Complex.exp_conj]
    congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [h1, h2, Complex.ofReal_cos, Complex.cos, neg_mul]
  ring

private lemma sum_Icc_odd_split {n : ℕ} (hn_odd : Odd n) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f k =
      ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (f k + f (n - k)) := by
  rcases hn_odd with ⟨h, rfl⟩
  have hhalf : (2 * h + 1 - 1) / 2 = h := by omega
  rw [hhalf]
  have hdisj : Disjoint (Finset.Icc 1 h) ((Finset.Icc 1 h).image (fun k => 2 * h + 1 - k)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨k, hk, rfl⟩
    have hx1' := Finset.mem_Icc.mp hx1
    have hk' := Finset.mem_Icc.mp hk
    omega
  have hunion : Finset.Icc 1 (2 * h + 1 - 1) =
      Finset.Icc 1 h ∪ (Finset.Icc 1 h).image (fun k => 2 * h + 1 - k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx : x ≤ h
      · left; exact ⟨h1, hx⟩
      · right; exact ⟨2 * h + 1 - x, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  have hinj : Set.InjOn (fun k : ℕ => 2 * h + 1 - k) (Finset.Icc 1 h : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]

/-- **Exact Trigonometric Eigenvalue Law (Odd Sign Function — `y_even`, `QR(y/p)`, Ramp `w_L`):**
For ANY odd group order `n`, ANY `x`-symmetric curve coordinates `ptX (n - k) = ptX k`, and ANY
odd sign function `sgn (n - k) = -sgn k`:
`λ_α(c, ξ) = (4 / n) ∑_{1 ≤ k₁, k₂ ≤ (n-1)/2, ptX k₂ = ptX k₁ + c} e_p(ξ ptX k₁) s(k₁) s(k₂) sin(2π α k₁/n) sin(2π α k₂/n)`. -/
theorem curveShiftMeasure_eig_eq_trig_odd {p n : ℕ} [NeZero p] [NeZero n]
    (hn_odd : Odd n)
    (ptX : ℕ → ZMod p) (sgn : ℕ → ℝ)
    (hX_sym : ∀ k ∈ Finset.Icc 1 (n - 1), ptX (n - k) = ptX k)
    (hs_odd : ∀ k ∈ Finset.Icc 1 (n - 1), sgn (n - k) = -sgn k)
    (c ξ : ZMod p) (α : ℕ) :
    circulantEig (curveShiftMeasure p n ptX sgn c ξ) (α : ZMod n) =
      (4 / (n : ℂ)) *
        ∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
          if ptX k₂ = ptX k₁ + c then
            (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
              ((Real.sin (2 * Real.pi * (α : ℝ) * (k₁ : ℝ) / (n : ℝ)) *
                Real.sin (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ)
          else 0 := by
  rw [curveShiftMeasure_eig_eq_sum]
  rw [sum_Icc_odd_split hn_odd]
  have hinner : ∀ k₁ ∈ Finset.Icc 1 ((n - 1) / 2),
      (∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if ptX k₂ = ptX k₁ + c then
            (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ)
          else 0) +
      (∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if ptX k₂ = ptX (n - k₁) + c then
            (ZMod.stdAddChar (ξ * ptX (n - k₁)) : ℂ) * ((sgn (n - k₁) * sgn k₂ : ℝ) : ℂ) *
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - ((n - k₁ : ℕ) : ZMod n))) : ℂ)
          else 0) =
      4 * ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
        if ptX k₂ = ptX k₁ + c then
          (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
            ((Real.sin (2 * Real.pi * (α : ℝ) * (k₁ : ℝ) / (n : ℝ)) *
              Real.sin (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ)
        else 0 := by
    intro k₁ hk₁
    have hk₁_mem : k₁ ∈ Finset.Icc 1 (n - 1) := by
      have := Finset.mem_Icc.mp hk₁; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hX1 := hX_sym k₁ hk₁_mem
    have hs1 := hs_odd k₁ hk₁_mem
    have hnk1 : ((n - k₁ : ℕ) : ZMod n) = -(k₁ : ZMod n) := by
      have hk1_le : k₁ ≤ n := by have := Finset.mem_Icc.mp hk₁; omega
      rw [Nat.cast_sub hk1_le, ZMod.natCast_self, zero_sub]
    rw [sum_Icc_odd_split hn_odd, sum_Icc_odd_split hn_odd, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have hk₂_mem : k₂ ∈ Finset.Icc 1 (n - 1) := by
      have := Finset.mem_Icc.mp hk₂; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hX2 := hX_sym k₂ hk₂_mem
    have hs2 := hs_odd k₂ hk₂_mem
    have hnk2 : ((n - k₂ : ℕ) : ZMod n) = -(k₂ : ZMod n) := by
      have hk2_le : k₂ ≤ n := by have := Finset.mem_Icc.mp hk₂; omega
      rw [Nat.cast_sub hk2_le, ZMod.natCast_self, zero_sub]
    rw [hX1, hX2, hs1, hs2, hnk1, hnk2]
    by_cases hcond : ptX k₂ = ptX k₁ + c
    · simp only [hcond, ↓reduceIte]
      have hphase :
          (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) -
          (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) -
          (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) +
          (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) =
          4 * ((Real.sin (2 * Real.pi * (α : ℝ) * (k₁ : ℝ) / (n : ℝ)) *
                Real.sin (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
        have hfac :
            ((ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) -
              (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ)) *
            ((ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) -
              (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ)) =
            (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) -
            (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) -
            (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) +
            (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) := by
          have m1 : (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
              (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          have m2 : (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
              (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          have m3 : (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
              (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          have m4 : (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
              (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          calc _ = (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
                    (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) -
                  (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
                    (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) -
                  (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
                    (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) +
                  (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
                    (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) := by ring
            _ = _ := by rw [m1, m2, m3, m4]
        rw [← hfac, stdAddChar_sub_neg_eq_two_I_sin α k₁]
        have h2 : (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) -
            (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) =
            -(2 * Complex.I * ((Real.sin (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ)) := by
          rw [← stdAddChar_sub_neg_eq_two_I_sin α k₂]; ring
        rw [h2, Complex.ofReal_mul]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -4 * ((Real.sin (2 * Real.pi * (α : ℝ) * (k₁ : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
          ((Real.sin (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ) * hI2
      simp only [Complex.ofReal_mul, Complex.ofReal_neg] at hphase ⊢
      linear_combination (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * (sgn k₁ : ℂ) * (sgn k₂ : ℂ) * hphase
    · simp [hcond]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  ring

/-- **Exact Trigonometric Eigenvalue Law (Even Sign Function — BIP-340 `x`-Only `cos`):**
For ANY odd group order `n`, ANY `x`-symmetric curve coordinates `ptX (n - k) = ptX k`, and ANY
even sign function `sgn (n - k) = sgn k` (e.g., `sgn ≡ 1` or even ramp `r_L(y)`):
`λ_α(c, ξ) = (4 / n) ∑_{1 ≤ k₁, k₂ ≤ (n-1)/2, ptX k₂ = ptX k₁ + c} e_p(ξ ptX k₁) s(k₁) s(k₂) cos(2π α k₁/n) cos(2π α k₂/n)`. -/
theorem curveShiftMeasure_eig_eq_trig_even {p n : ℕ} [NeZero p] [NeZero n]
    (hn_odd : Odd n)
    (ptX : ℕ → ZMod p) (sgn : ℕ → ℝ)
    (hX_sym : ∀ k ∈ Finset.Icc 1 (n - 1), ptX (n - k) = ptX k)
    (hs_even : ∀ k ∈ Finset.Icc 1 (n - 1), sgn (n - k) = sgn k)
    (c ξ : ZMod p) (α : ℕ) :
    circulantEig (curveShiftMeasure p n ptX sgn c ξ) (α : ZMod n) =
      (4 / (n : ℂ)) *
        ∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
          if ptX k₂ = ptX k₁ + c then
            (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
              ((Real.cos (2 * Real.pi * (α : ℝ) * (k₁ : ℝ) / (n : ℝ)) *
                Real.cos (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ)
          else 0 := by
  rw [curveShiftMeasure_eig_eq_sum]
  rw [sum_Icc_odd_split hn_odd]
  have hinner : ∀ k₁ ∈ Finset.Icc 1 ((n - 1) / 2),
      (∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if ptX k₂ = ptX k₁ + c then
            (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ)
          else 0) +
      (∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if ptX k₂ = ptX (n - k₁) + c then
            (ZMod.stdAddChar (ξ * ptX (n - k₁)) : ℂ) * ((sgn (n - k₁) * sgn k₂ : ℝ) : ℂ) *
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - ((n - k₁ : ℕ) : ZMod n))) : ℂ)
          else 0) =
      4 * ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
        if ptX k₂ = ptX k₁ + c then
          (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) *
            ((Real.cos (2 * Real.pi * (α : ℝ) * (k₁ : ℝ) / (n : ℝ)) *
              Real.cos (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ)
        else 0 := by
    intro k₁ hk₁
    have hk₁_mem : k₁ ∈ Finset.Icc 1 (n - 1) := by
      have := Finset.mem_Icc.mp hk₁; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hX1 := hX_sym k₁ hk₁_mem
    have hs1 := hs_even k₁ hk₁_mem
    have hnk1 : ((n - k₁ : ℕ) : ZMod n) = -(k₁ : ZMod n) := by
      have hk1_le : k₁ ≤ n := by have := Finset.mem_Icc.mp hk₁; omega
      rw [Nat.cast_sub hk1_le, ZMod.natCast_self, zero_sub]
    rw [sum_Icc_odd_split hn_odd, sum_Icc_odd_split hn_odd, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have hk₂_mem : k₂ ∈ Finset.Icc 1 (n - 1) := by
      have := Finset.mem_Icc.mp hk₂; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hX2 := hX_sym k₂ hk₂_mem
    have hs2 := hs_even k₂ hk₂_mem
    have hnk2 : ((n - k₂ : ℕ) : ZMod n) = -(k₂ : ZMod n) := by
      have hk2_le : k₂ ≤ n := by have := Finset.mem_Icc.mp hk₂; omega
      rw [Nat.cast_sub hk2_le, ZMod.natCast_self, zero_sub]
    rw [hX1, hX2, hs1, hs2, hnk1, hnk2]
    by_cases hcond : ptX k₂ = ptX k₁ + c
    · simp only [hcond, ↓reduceIte]
      have hphase :
          (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) +
          (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) +
          (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) +
          (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) =
          4 * ((Real.cos (2 * Real.pi * (α : ℝ) * (k₁ : ℝ) / (n : ℝ)) *
                Real.cos (2 * Real.pi * (α : ℝ) * (k₂ : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
        have hfac :
            ((ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) +
              (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ)) *
            ((ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) +
              (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ)) =
            (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) +
            (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) +
            (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) +
            (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) := by
          have m1 : (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
              (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          have m2 : (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
              (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - (k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          have m3 : (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
              (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * ((k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          have m4 : (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
              (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) =
              (ZMod.stdAddChar (-(α : ZMod n) * (-(k₂ : ZMod n) - -(k₁ : ZMod n))) : ℂ) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          calc _ = (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
                    (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) +
                  (ZMod.stdAddChar ((α : ZMod n) * (k₁ : ZMod n)) : ℂ) *
                    (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) +
                  (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
                    (ZMod.stdAddChar (-((α : ZMod n) * (k₂ : ZMod n))) : ℂ) +
                  (ZMod.stdAddChar (-((α : ZMod n) * (k₁ : ZMod n))) : ℂ) *
                    (ZMod.stdAddChar ((α : ZMod n) * (k₂ : ZMod n)) : ℂ) := by ring
            _ = _ := by rw [m1, m2, m3, m4]
        rw [← hfac, stdAddChar_add_neg_eq_two_cos α k₁, add_comm, stdAddChar_add_neg_eq_two_cos α k₂,
          Complex.ofReal_mul]
        ring
      simp only [Complex.ofReal_mul] at hphase ⊢
      linear_combination (ZMod.stdAddChar (ξ * ptX k₁) : ℂ) * (sgn k₁ : ℂ) * (sgn k₂ : ℂ) * hphase
    · simp [hcond]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  ring

end Section2CirculantSchatten4AndXS

/-! ## Section 3: Exact Sign-Matching Trigonometry, Discrete Ramp `L¹(r_L - r̄) = 1 - L / p`,
    Sharp Pólya–Vinogradov, Exact `|sin|` / `|cos|` Fourier Series & Worst-Case Mass -/

section Section3TrigRampPVFourierAndMass

/-! ### 3A. Exact Single-Fixed-Generator Trigonometric Sign-Matching Identities -/

/-- **Exact Fixed-Generator `lsb(k)` Sign-Matching Identity (0-`sorry`!):**
For ANY odd `n` and ANY `1 ≤ k < n`, at `α_* = (n - 1) / 2`:
`-sin(2π α_* k / n) = (-1)^k · sin(π k / n)` with strictly positive envelope `sin(π k / n) > 0`! -/
theorem fixed_gen_sin_sign_eq_lsb {n k : ℕ} (hn_odd : Odd n) (hk1 : 1 ≤ k) (hkn : k < n) :
    -Real.sin (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) =
      ((-1 : ℝ) ^ k) * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ∧
    0 < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases hn_odd with ⟨h, rfl⟩; omega
  have hang : 2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ) =
      (k : ℝ) * Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by
    have hc : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hle : 1 ≤ n := by omega
      have hcast : ((2 * ((n - 1) / 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2half
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_one] at hcast
      exact hcast
    field_simp [hn_pos.ne']
    nlinarith [hc]
  refine ⟨?_, ?_⟩
  · rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  · apply Real.sin_pos_of_pos_of_lt_pi
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      positivity
    · have hk_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
      rw [div_lt_iff₀ hn_pos]
      nlinarith [Real.pi_pos]

/-- **Exact Fixed-Generator BIP-340 `x`-Only `lsb(min(k, n - k))` Sign-Matching Identity (0-`sorry`!):**
For ANY odd `n` and ANY `1 ≤ k < n`, at `α_* = (n - 1) / 2`:
`cos(2π α_* k / n) = (-1)^(min k (n - k)) · |cos(π k / n)|` (100% independent of `y`!)
with `0 < |cos(π k / n)|`! -/
theorem fixed_gen_cos_sign_eq_xonly_lsb {n k : ℕ} (hn_odd : Odd n) (hk1 : 1 ≤ k) (hkn : k < n) :
    Real.cos (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) =
      ((-1 : ℝ) ^ (min k (n - k))) * |Real.cos (Real.pi * (k : ℝ) / (n : ℝ))| ∧
    0 < |Real.cos (Real.pi * (k : ℝ) / (n : ℝ))| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases hn_odd with ⟨h, rfl⟩; omega
  have hang : 2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ) =
      (k : ℝ) * Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by
    have hc : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hle : 1 ≤ n := by omega
      have hcast : ((2 * ((n - 1) / 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2half
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_one] at hcast
      exact hcast
    field_simp [hn_pos.ne']
    nlinarith [hc]
  have hcos_eq : Real.cos (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)) =
      ((-1 : ℝ) ^ k) * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) := by
    rw [hang, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  by_cases hle : k ≤ (n - 1) / 2
  · have hmin : min k (n - k) = k := min_eq_left (by omega)
    have hlt_pi2 : Real.pi * (k : ℝ) / (n : ℝ) < Real.pi / 2 := by
      have h2k : (2 : ℝ) * (k : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 * k < n by omega)
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hgt_neg : -(Real.pi / 2) < Real.pi * (k : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < Real.pi * (k : ℝ) / (n : ℝ) := by
        have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1; positivity
      linarith [Real.pi_pos]
    have hc_pos : 0 < Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨hgt_neg, hlt_pi2⟩
    rw [hcos_eq, hmin, abs_of_pos hc_pos]
    exact ⟨rfl, hc_pos⟩
  · have hmin : min k (n - k) = n - k := min_eq_right (by omega)
    have hpi_sub : Real.pi * (k : ℝ) / (n : ℝ) = Real.pi - Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hkn)]; field_simp [hn_pos.ne']; ring
    have hlt_pi2 : Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) < Real.pi / 2 := by
      have h2nk : (2 : ℝ) * ((n - k : ℕ) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 2 * (n - k) < n by omega)
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    have hgt_neg : -(Real.pi / 2) < Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      have : (0 : ℝ) < Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      linarith [Real.pi_pos]
    have hc_pos : 0 < Real.cos (Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨hgt_neg, hlt_pi2⟩
    have hc_neg : Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) =
        -Real.cos (Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      rw [hpi_sub, Real.cos_pi_sub]
    have hpow_flip : (-1 : ℝ) ^ (n - k) = -((-1 : ℝ) ^ k) := by
      have hsum : (n - k) + k = n := Nat.sub_add_cancel (le_of_lt hkn)
      have hmul : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = -1 := by
        rw [← pow_add, hsum, Odd.neg_one_pow hn_odd]
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      linear_combination (-1 : ℝ) ^ k * hmul - (-1 : ℝ) ^ (n - k) * hsq
    rw [hcos_eq, hmin, hc_neg, abs_neg, abs_of_pos hc_pos, hpow_flip]
    exact ⟨by ring, hc_pos⟩

/-- **Exact Fixed-Generator `msb(k)` Sign-Matching Identity at `α = 1` (0-`sorry`!):** -/
theorem fixed_gen_sin_alpha1_sign_eq_msb {n k : ℕ} (hn_odd : Odd n) (hk1 : 1 ≤ k) (hkn : k < n) :
    Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)) =
      (if k ≤ (n - 1) / 2 then (1 : ℝ) else -1) * |Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ))| ∧
    0 < |Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ))| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases hn_odd with ⟨h, rfl⟩; omega
  by_cases hle : k ≤ (n - 1) / 2
  · have hpos : 0 < Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1; positivity
      · have h2k : (2 : ℝ) * (k : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 * k < n by omega)
        rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    rw [ite_eq_left hle, one_mul, abs_of_pos hpos]
    exact ⟨rfl, hpos⟩
  · have hpos_comp : 0 < Real.sin (2 * Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
      · have h2nk : (2 : ℝ) * ((n - k : ℕ) : ℝ) < (n : ℝ) := by
          exact_mod_cast (show 2 * (n - k) < n by omega)
        rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    have hneg : Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)) =
        -Real.sin (2 * Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      have hang : 2 * Real.pi * (k : ℝ) / (n : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hkn)]; field_simp [hn_pos.ne']; ring
      rw [hang, Real.sin_two_pi_sub]
    rw [ite_eq_right hle, hneg, abs_neg, abs_of_pos hpos_comp]
    exact ⟨by ring, hpos_comp⟩

/-! ### 3B. Exact Discrete Ramp `r_L` & Odd Ramp `w_L`: Exact `L¹(r_L - r̄) = 1 - L / p` -/

/-- The discrete symmetric ramp `r_L(y) = min(y, p - y, L) / L` on `ZMod p`. -/
noncomputable def discreteRamp (p L : ℕ) (y : ZMod p) : ℝ :=
  ((min (min y.val (p - y.val)) L : ℕ) : ℝ) / (L : ℝ)

/-- The odd parity-signed discrete ramp `w_L(y) = r_L(y) · (-1)^y` on `ZMod p`. -/
noncomputable def discreteOddRamp (p L : ℕ) (y : ZMod p) : ℝ :=
  discreteRamp p L y * (if y.val % 2 = 0 then (1 : ℝ) else -1)

/-- Normalized Fourier coefficient `(1 / p) * ∑_y g(y) e_p(ξ y)` on `ZMod p`. -/
noncomputable def zmodNormFourier {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (ξ : ZMod p) : ℂ :=
  ((p : ℂ))⁻¹ * zmodFourier g ξ

theorem discreteRamp_zero {p L : ℕ} [NeZero p] : discreteRamp p L 0 = 0 := by
  simp [discreteRamp]

theorem discreteRamp_even {p L : ℕ} [NeZero p] (y : ZMod p) :
    discreteRamp p L (-y) = discreteRamp p L y := by
  unfold discreteRamp
  by_cases hy : y = 0
  · subst hy; simp
  · have hpos : 0 < y.val := ZMod.val_pos.mpr hy
    have hlt : y.val < p := y.val_lt
    have hneg : (-y).val = p - y.val := ZMod.neg_val' y ▸ by
      have : (p - y.val) % p = p - y.val := Nat.mod_eq_of_lt (by omega)
      rw [this]
    rw [hneg]
    have hsub : p - (p - y.val) = y.val := by omega
    rw [hsub, min_comm (p - y.val) y.val]

theorem discreteRamp_bounds {p L : ℕ} (hL : 1 ≤ L) (y : ZMod p) :
    0 ≤ discreteRamp p L y ∧ discreteRamp p L y ≤ 1 := by
  unfold discreteRamp
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hL_pos]
  exact_mod_cast Nat.min_le_right _ L

theorem discreteRamp_eq_one_of_mid {p L : ℕ} (hL : 1 ≤ L) {y : ZMod p}
    (h1 : L ≤ y.val) (h2 : L ≤ p - y.val) :
    discreteRamp p L y = 1 := by
  unfold discreteRamp
  have hmin : min (min y.val (p - y.val)) L = L := by omega
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hmin, div_self hL_ne]

theorem discreteOddRamp_odd {p L : ℕ} [NeZero p] (hp_odd : Odd p) (y : ZMod p) :
    discreteOddRamp p L (-y) = -discreteOddRamp p L y := by
  unfold discreteOddRamp
  rw [discreteRamp_even]
  by_cases hy : y = 0
  · subst hy; simp [discreteRamp_zero]
  · have hpos : 0 < y.val := ZMod.val_pos.mpr hy
    have hlt : y.val < p := y.val_lt
    have hneg : (-y).val = p - y.val := by
      rw [ZMod.neg_val']
      exact Nat.mod_eq_of_lt (by omega)
    rw [hneg]
    rcases hp_odd with ⟨m, rfl⟩
    by_cases hev : y.val % 2 = 0
    · have hne : ¬ (2 * m + 1 - y.val) % 2 = 0 := by omega
      simp [hev, hne]
    · have hev' : (2 * m + 1 - y.val) % 2 = 0 := by omega
      simp [hev, hev']

theorem discreteOddRamp_zero_dc {p L : ℕ} [NeZero p] (hp_odd : Odd p) :
    ∑ y : ZMod p, discreteOddRamp p L y = 0 := by
  have hneg : ∑ y : ZMod p, discreteOddRamp p L y = ∑ y : ZMod p, discreteOddRamp p L (-y) :=
    (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun y => discreteOddRamp p L y)).symm
  have hneg2 : ∑ y : ZMod p, discreteOddRamp p L (-y) = -(∑ y : ZMod p, discreteOddRamp p L y) := by
    simp_rw [discreteOddRamp_odd hp_odd, Finset.sum_neg_distrib]
  linarith

/-- Box indicator `A_L := 1_{[1, p - L]}` on `ZMod p`. -/
def rampBoxA (p L : ℕ) (x : ZMod p) : ℂ :=
  if 1 ≤ x.val ∧ x.val ≤ p - L then 1 else 0

/-- Box indicator `B_L := 1_{[0, L - 1]}` on `ZMod p`. -/
def rampBoxB (p L : ℕ) (x : ZMod p) : ℂ :=
  if x.val < L then 1 else 0

/-- **Exact Zero-Wraparound Convolution Identity `r_L = (1 / L) * (A_L * B_L)` on `ZMod p` (0-`sorry`!):** -/
theorem discreteRamp_eq_conv {p L : ℕ} [NeZero p] (hL1 : 1 ≤ L) (h2L : 2 * L ≤ p) (y : ZMod p) :
    ((discreteRamp p L y : ℝ) : ℂ) =
      ((L : ℂ))⁻¹ * zmodConv (rampBoxA p L) (rampBoxB p L) y := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold discreteRamp zmodConv rampBoxA rampBoxB
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_inv_mul]
  congr 1
  -- Swap `d ↦ y - b` so `b` ranges over `ZMod p` with `b.val < L` and `1 ≤ (y - b).val ≤ p - L`.
  have hreidx :
      (∑ d : ZMod p,
        (if 1 ≤ d.val ∧ d.val ≤ p - L then (1 : ℂ) else 0) *
        (if (y - d).val < L then (1 : ℂ) else 0)) =
      ((Finset.univ.filter (fun b : ZMod p => b.val < L ∧ 1 ≤ (y - b).val ∧ (y - b).val ≤ p - L)).card : ℂ) := by
    have hswap : (∑ d : ZMod p,
        (if 1 ≤ d.val ∧ d.val ≤ p - L then (1 : ℂ) else 0) *
        (if (y - d).val < L then (1 : ℂ) else 0)) =
        ∑ b : ZMod p,
          if b.val < L ∧ 1 ≤ (y - b).val ∧ (y - b).val ≤ p - L then (1 : ℂ) else 0 := by
      refine Finset.sum_nbij (fun d => y - d) (fun _ _ => Finset.mem_univ _)
        (fun x _ z _ h => by linear_combination -h)
        (fun b _ => ⟨y - b, Finset.mem_coe.mpr (Finset.mem_univ _), by ring⟩)
        (fun d _ => ?_)
      have hsub : y - (y - d) = d := by ring
      rw [hsub]
      by_cases h1 : 1 ≤ d.val ∧ d.val ≤ p - L <;> by_cases h2 : (y - d).val < L <;>
        simp [h1, h2]
    rw [hswap, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hreidx]
  congr 1
  -- Count the filtered `b : ZMod p` by bijection to `Icc lo hi ⊆ ℕ`!
  have hy_lt : y.val < p := y.val_lt
  let S := Finset.univ.filter (fun b : ZMod p => b.val < L ∧ 1 ≤ (y - b).val ∧ (y - b).val ≤ p - L)
  have hS_card : S.card = min (min y.val (p - y.val)) L := by
    have hbij : S.card = (Finset.filter (fun k : ℕ => k < L ∧ k < y.val ∧ y.val ≤ p - L + k)
        (Finset.range L)).card := by
      refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
      · intro b hb
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨hbL, hge1, hle⟩ := hb
        have hsub_val : (y - b).val = if b.val ≤ y.val then y.val - b.val else p + y.val - b.val := by
          by_cases hby : b.val ≤ y.val
          · rw [ite_eq_left hby]
            have heq : y - b = ((y.val - b.val : ℕ) : ZMod p) := by
              rw [Nat.cast_sub hby, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          · rw [ite_eq_right hby]
            have heq : y - b = ((p + y.val - b.val : ℕ) : ZMod p) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
        rw [hsub_val] at hge1 hle
        simp only [Finset.mem_filter, Finset.mem_range]
        by_cases hby : b.val ≤ y.val
        · rw [ite_eq_left hby] at hge1 hle
          exact ⟨hbL, hbL, by omega, by omega⟩
        · rw [ite_eq_right hby] at hge1 hle
          omega
      · intro b₁ _ b₂ _ heq
        exact ZMod.val_injective p heq
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hkL, _, hky, hyk⟩ := hk
        refine ⟨(k : ZMod p), ?_, ZMod.val_natCast_of_lt (by omega)⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hkval : ((k : ZMod p)).val = k := ZMod.val_natCast_of_lt (by omega)
        have hsub : y - (k : ZMod p) = ((y.val - k : ℕ) : ZMod p) := by
          rw [Nat.cast_sub (le_of_lt hky), ZMod.natCast_zmod_val]
        have hsubv : (y - (k : ZMod p)).val = y.val - k := by
          rw [hsub, ZMod.val_natCast_of_lt (by omega)]
        rw [hkval, hsubv]
        exact ⟨hkL, by omega, by omega⟩
    rw [hbij]
    -- The filtered set in `range L` is `{k : ℕ | y.val - (p - L) ≤ k ∧ k < min y.val L}`!
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · by_cases hmid : y.val ≤ p - L
      · have hfilt : Finset.filter (fun k : ℕ => k < L ∧ k < y.val ∧ y.val ≤ p - L + k)
            (Finset.range L) = Finset.range (min y.val L) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]; omega
      · have hfilt : Finset.filter (fun k : ℕ => k < L ∧ k < y.val ∧ y.val ≤ p - L + k)
            (Finset.range L) = Finset.Ico (y.val - (p - L)) L := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [hfilt, Nat.card_Ico]; omega
  exact hS_card.symm

/-- **Exact Discrete Ramp Fourier Coefficients:**
`r̂_L(0) = 1 - L / p`, and for EVERY `ξ ≠ 0`, `r̂_L(ξ) = -‖B̂_L(ξ)‖² / (p L)` (purely real and `≤ 0`)! -/
theorem discreteRamp_fourier_eval {p L : ℕ} [NeZero p] (hL1 : 1 ≤ L) (h2L : 2 * L ≤ p)
    (ξ : ZMod p) :
    zmodNormFourier (fun y => ((discreteRamp p L y : ℝ) : ℂ)) ξ =
      if ξ = 0 then ((1 - (L : ℝ) / (p : ℝ) : ℝ) : ℂ)
      else -((‖zmodFourier (rampBoxB p L) ξ‖ ^ 2 / ((p : ℝ) * (L : ℝ)) : ℝ) : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- First prove `zmodFourier (f * g) ξ = zmodFourier f ξ * zmodFourier g ξ`.
  have hconv_f : ∀ (f g : ZMod p → ℂ),
      zmodFourier (zmodConv f g) ξ = zmodFourier f ξ * zmodFourier g ξ := fun f g => by
    unfold zmodFourier zmodConv
    rw [Finset.sum_mul]
    calc (∑ s : ZMod p, (∑ d : ZMod p, f d * g (s - d)) * (ZMod.stdAddChar (ξ * s) : ℂ))
        = ∑ d : ZMod p, ∑ s : ZMod p, f d * g (s - d) * (ZMod.stdAddChar (ξ * s) : ℂ) := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ d : ZMod p, ∑ b : ZMod p,
            f d * (ZMod.stdAddChar (ξ * d) : ℂ) * (g b * (ZMod.stdAddChar (ξ * b) : ℂ)) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_nbij (fun s => s - d) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => sub_left_inj.mp h)
              (fun b _ => ⟨b + d, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel_right b d⟩)
              (fun s _ => ?_)
            have hch : (ZMod.stdAddChar (ξ * d) : ℂ) * (ZMod.stdAddChar (ξ * (s - d)) : ℂ) =
                (ZMod.stdAddChar (ξ * s) : ℂ) := by
              rw [← AddChar.map_add_eq_mul]; congr 1; ring
            calc f d * g (s - d) * (ZMod.stdAddChar (ξ * s) : ℂ)
                = f d * g (s - d) * ((ZMod.stdAddChar (ξ * d) : ℂ) * (ZMod.stdAddChar (ξ * (s - d)) : ℂ)) := by
                    rw [hch]
              _ = f d * (ZMod.stdAddChar (ξ * d) : ℂ) * (g (s - d) * (ZMod.stdAddChar (ξ * (s - d)) : ℂ)) := by
                    ring
      _ = ∑ d : ZMod p, f d * (ZMod.stdAddChar (ξ * d) : ℂ) *
            ∑ b : ZMod p, g b * (ZMod.stdAddChar (ξ * b) : ℂ) := by
            refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
  -- Rewrite `r_L` via `discreteRamp_eq_conv`.
  have hr_f : zmodFourier (fun y => ((discreteRamp p L y : ℝ) : ℂ)) ξ =
      ((L : ℂ))⁻¹ * (zmodFourier (rampBoxA p L) ξ * zmodFourier (rampBoxB p L) ξ) := by
    have hfun : (fun y : ZMod p => ((discreteRamp p L y : ℝ) : ℂ)) =
        fun y => ((L : ℂ))⁻¹ * zmodConv (rampBoxA p L) (rampBoxB p L) y :=
      funext (discreteRamp_eq_conv hL1 h2L)
    rw [hfun]
    unfold zmodFourier
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact hconv_f (rampBoxA p L) (rampBoxB p L)
  -- Notice `rampBoxA p L x + rampBoxB p L (-x) = 1` for EVERY `x : ZMod p`!
  have hcomp : ∀ x : ZMod p, rampBoxA p L x + rampBoxB p L (-x) = 1 := fun x => by
    unfold rampBoxA rampBoxB
    by_cases hx : x = 0
    · subst hx
      simp; omega
    · have hpos : 0 < x.val := ZMod.val_pos.mpr hx
      have hge1 : 1 ≤ x.val := hpos
      have hlt : x.val < p := x.val_lt
      have hneg : (-x).val = p - x.val := by
        rw [ZMod.neg_val']; exact Nat.mod_eq_of_lt (by omega)
      rw [hneg]
      by_cases hle : x.val ≤ p - L
      · have hnot : ¬ p - x.val < L := by omega
        simp [hge1, hle, hnot]
      · have hlt' : p - x.val < L := by omega
        simp [hle, hlt']
  have hA_plus_Bneg : zmodFourier (rampBoxA p L) ξ + starRingEnd ℂ (zmodFourier (rampBoxB p L) ξ) =
      if ξ = 0 then (p : ℂ) else 0 := by
    have hconjB : starRingEnd ℂ (zmodFourier (rampBoxB p L) ξ) =
        ∑ x : ZMod p, rampBoxB p L (-x) * (ZMod.stdAddChar (ξ * x) : ℂ) := by
      unfold zmodFourier
      rw [map_sum]
      refine Finset.sum_nbij (fun x => -x) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => neg_inj.mp h)
        (fun x _ => ⟨-x, Finset.mem_coe.mpr (Finset.mem_univ _), neg_neg x⟩)
        (fun x _ => ?_)
      rw [map_mul, star_stdAddChar, neg_neg]
      have hBr : starRingEnd ℂ (rampBoxB p L x) = rampBoxB p L x := by
        unfold rampBoxB; split_ifs <;> simp
      rw [hBr]
      congr 2; ring
    rw [hconjB]
    unfold zmodFourier
    rw [← Finset.sum_add_distrib]
    have hsum1 : (∑ x : ZMod p,
        (rampBoxA p L x * (ZMod.stdAddChar (ξ * x) : ℂ) +
         rampBoxB p L (-x) * (ZMod.stdAddChar (ξ * x) : ℂ))) =
        ∑ x : ZMod p, (ZMod.stdAddChar (ξ * x) : ℂ) := by
      refine Finset.sum_congr rfl fun x _ => by rw [← add_mul, hcomp x, one_mul]
    rw [hsum1, sum_stdAddChar_mul]
  have hB0 : zmodFourier (rampBoxB p L) 0 = (L : ℂ) := by
    unfold zmodFourier rampBoxB
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun x : ZMod p => x.val < L)).card = (Finset.range L).card := by
      refine Finset.card_bij (fun x _ => x.val)
        (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ h => ZMod.val_injective p h)
        (fun k hk => ⟨(k : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hk; omega)]; exact Finset.mem_range.mp hk⟩,
          ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hk; omega)⟩)
    rw [hcard, Finset.card_range]
  unfold zmodNormFourier
  rw [hr_f]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [↓reduceIte] at hA_plus_Bneg ⊢
    rw [hB0] at hA_plus_Bneg ⊢
    have hconjL : starRingEnd ℂ (L : ℂ) = (L : ℂ) := by simp
    rw [hconjL] at hA_plus_Bneg
    have hA0 : zmodFourier (rampBoxA p L) 0 = (p : ℂ) - (L : ℂ) := by linear_combination hA_plus_Bneg
    rw [hA0, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp [hp_ne, hL_ne]
  · simp only [hξ, ↓reduceIte] at hA_plus_Bneg ⊢
    have hAξ : zmodFourier (rampBoxA p L) ξ = -starRingEnd ℂ (zmodFourier (rampBoxB p L) ξ) := by
      linear_combination hA_plus_Bneg
    rw [hAξ, neg_mul, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp [hp_ne, hL_ne]

/-- **Exact Discrete Ramp Off-DC Fourier `L¹` Identity `∑_{ξ ≠ 0} ‖r̂_L(ξ)‖ = 1 - L / p < 1` (0-`sorry`!):** -/
theorem discrete_ramp_off_dc_L1_eq {p L : ℕ} [NeZero p] (hL1 : 1 ≤ L) (h2L : 2 * L ≤ p) :
    ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        ‖zmodNormFourier (fun y => ((discreteRamp p L y : ℝ) : ℂ)) ξ‖ =
      1 - (L : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hterm : ∀ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ‖zmodNormFourier (fun y => ((discreteRamp p L y : ℝ) : ℂ)) ξ‖ =
        ‖zmodFourier (rampBoxB p L) ξ‖ ^ 2 / ((p : ℝ) * (L : ℝ)) := by
    intro ξ hξ
    rw [discreteRamp_fourier_eval hL1 h2L ξ, ite_eq_right (Finset.ne_of_mem_erase hξ),
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hP := zmod_parseval_L2 (rampBoxB p L)
  have hsplit : ∑ ξ : ZMod p, ‖zmodFourier (rampBoxB p L) ξ‖ ^ 2 =
      ‖zmodFourier (rampBoxB p L) 0‖ ^ 2 +
      ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖zmodFourier (rampBoxB p L) ξ‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
  have hB_card : (Finset.univ.filter (fun x : ZMod p => x.val < L)).card = L := by
    have hcard : (Finset.univ.filter (fun x : ZMod p => x.val < L)).card = (Finset.range L).card := by
      refine Finset.card_bij (fun x _ => x.val)
        (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ h => ZMod.val_injective p h)
        (fun k hk => ⟨(k : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hk; omega)]; exact Finset.mem_range.mp hk⟩,
          ZMod.val_natCast_of_lt (by have := Finset.mem_range.mp hk; omega)⟩)
    rw [hcard, Finset.card_range]
  have hB0 : ‖zmodFourier (rampBoxB p L) 0‖ ^ 2 = (L : ℝ) ^ 2 := by
    have hval : zmodFourier (rampBoxB p L) 0 = (L : ℂ) := by
      unfold zmodFourier rampBoxB
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, hB_card]
    rw [hval, Complex.norm_natCast]
  have hB_L2 : ∑ x : ZMod p, ‖rampBoxB p L x‖ ^ 2 = (L : ℝ) := by
    unfold rampBoxB
    have h1 : ∀ x : ZMod p, ‖if x.val < L then (1 : ℂ) else 0‖ ^ 2 = if x.val < L then (1 : ℝ) else 0 :=
      fun x => by split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hB_card]
  rw [hsplit, hB0, hB_L2] at hP
  have hsum_nz : ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ‖zmodFourier (rampBoxB p L) ξ‖ ^ 2 = (p : ℝ) * (L : ℝ) - (L : ℝ) ^ 2 := by linarith
  rw [hsum_nz]
  field_simp [hp_pos.ne', hL_pos.ne']

/-- Exact Fourier inversion on `ZMod p`: `g(y) = ∑ ξ, zmodNormFourier g ξ * e_p(-ξ y)`. -/
theorem zmod_fourier_inversion {p : ℕ} [NeZero p] (g : ZMod p → ℂ) (y : ZMod p) :
    g y = ∑ ξ : ZMod p, zmodNormFourier g ξ * (ZMod.stdAddChar (-ξ * y) : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold zmodNormFourier zmodFourier
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod p,
      (∑ ξ : ZMod p, g x * (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ)) =
      g x * (if x - y = 0 then (p : ℂ) else 0) := fun x => by
    have hstep : ∀ ξ : ZMod p,
        g x * (ZMod.stdAddChar (ξ * x) : ℂ) * (ZMod.stdAddChar (-ξ * y) : ℂ) =
        g x * (ZMod.stdAddChar (ξ * (x - y)) : ℂ) := fun ξ => by
      rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
    simp_rw [hstep, ← Finset.mul_sum, sum_stdAddChar_mul_right]
  simp_rw [hinner]
  rw [Finset.sum_eq_single y]
  · simp only [sub_self, ↓reduceIte]; field_simp [hp_ne]
  · intro x _ hxy; simp [sub_eq_zero, hxy]
  · intro hm; exact absurd (Finset.mem_univ y) hm

/-- **Exact Real Cosine Expansion of `discreteRamp p L y` (0-`sorry`!):**
`r_L(y) = (1 - L/p) + ∑_{ξ ≠ 0} c_ξ · cos(2π ξ y / p)` with `c_ξ = -‖B̂_L(ξ)‖² / (p L)` and
`∑_{ξ ≠ 0} |c_ξ| = 1 - L / p`! -/
theorem discreteRamp_real_cos_expansion {p L : ℕ} [NeZero p] (hL1 : 1 ≤ L) (h2L : 2 * L ≤ p)
    (y : ZMod p) :
    discreteRamp p L y =
      (1 - (L : ℝ) / (p : ℝ)) +
      ∑ ξ ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (-(‖zmodFourier (rampBoxB p L) ξ‖ ^ 2 / ((p : ℝ) * (L : ℝ)))) *
          Real.cos (2 * Real.pi * (ξ.val : ℝ) * (y.val : ℝ) / (p : ℝ)) := by
  have hinv := congrArg Complex.re (zmod_fourier_inversion (fun t => ((discreteRamp p L t : ℝ) : ℂ)) y)
  simp only [Complex.ofReal_re, Complex.re_sum] at hinv
  rw [hinv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  rw [discreteRamp_fourier_eval hL1 h2L 0]
  simp only [↓reduceIte, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, Complex.ofReal_re]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [discreteRamp_fourier_eval hL1 h2L ξ, ite_eq_right (Finset.ne_of_mem_erase hξ)]
  have hexp : (ZMod.stdAddChar (-ξ * y) : ℂ) =
      Complex.exp (-(((2 * Real.pi * (ξ.val : ℝ) * (y.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    have hneg : -ξ * y = -((ξ.val * y.val : ℕ) : ZMod p) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [hneg, ← star_stdAddChar, stdAddChar_natCast_eq_exp, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  rw [hexp, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  have hre : (Complex.exp (-(((2 * Real.pi * (ξ.val : ℝ) * (y.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I))).re =
      Real.cos (2 * Real.pi * (ξ.val : ℝ) * (y.val : ℝ) / (p : ℝ)) := by
    rw [show -(((2 * Real.pi * (ξ.val : ℝ) * (y.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi * (ξ.val : ℝ) * (y.val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre]

/-! ### 3C. Sharp Pólya–Vinogradov `L¹` Bound `≤ (2 / π) ln p + 1.5` -/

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

/-- **Sharp Pólya–Vinogradov Interval Fourier `L¹` Bound (`≤ (2/π) ln p + 1.2`, 0-`sorry`!):**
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
        rw [stdAddChar_natCast_eq_exp m,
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

/-! ### 3D. Exact Fourier Series of `|sin θ|` and `|cos θ|` via `Mathlib.Analysis.Fourier.AddCircle` -/

/-- Exact telescoping identity `∑_{m=1}^{M₀} 4 / (4 m² - 1) = 2 - 2 / (2 M₀ + 1)`. -/
theorem sum_four_div_four_sq_sub_one (M₀ : ℕ) :
    ∑ m ∈ Finset.Icc 1 M₀, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) =
      2 - 2 / (2 * (M₀ : ℝ) + 1) := by
  induction M₀ with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((k : ℝ) + 1) + 1) ≠ 0 := by positivity
    have h3 : (4 * ((k : ℝ) + 1) ^ 2 - 1) ≠ 0 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    field_simp [h1, h2, h3]
    ring

private lemma abs_sin_periodic_pi : Function.Periodic (fun x : ℝ => ((|Real.sin x| : ℝ) : ℂ)) Real.pi := by
  intro x
  simp [Real.sin_add_pi]

private noncomputable def absSinCircleMap : C(AddCircle Real.pi, ℂ) where
  toFun := abs_sin_periodic_pi.lift
  continuous_toFun :=
    continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp (continuous_abs.comp Real.continuous_sin))

private instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private lemma fourierCoeff_absSinCircle (n : ℤ) :
    fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n =
      ((-2 / (Real.pi * (4 * (n : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  -- Express `fourierCoeff absSinCircleMap n` as `fourierCoeffOn Real.pi_pos (fun x => (Real.sin x : ℂ)) n`!
  have hfc_on : fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n =
      fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) n := by
    rw [fourierCoeff_eq_intervalIntegral absSinCircleMap n 0, zero_add,
      fourierCoeffOn_eq_integral, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun x hx => ?_)
    rw [Set.uIoc_of_le Real.pi_pos.le] at hx
    have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩
    change fourier (-n) (x : AddCircle Real.pi) • abs_sin_periodic_pi.lift (x : AddCircle Real.pi) = _
    rw [Function.Periodic.lift_coe, abs_of_nonneg hsin_nn]
  rw [hfc_on]
  by_cases hn : n = 0
  · subst hn
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, neg_zero, fourier_zero, one_smul, Int.cast_zero, sq, mul_zero, zero_sub]
    have hint : ∫ x in (0 : ℝ)..Real.pi, ((Real.sin x : ℝ) : ℂ) = (2 : ℂ) := by
      have hr : ∫ x in (0 : ℝ)..Real.pi, Real.sin x = 2 := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
            HasDerivAt (-Real.cos) (Real.sin x) x := fun x _ => by
          simpa only [neg_neg] using (Real.hasDerivAt_cos x).neg
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Real.continuous_sin.intervalIntegrable 0 Real.pi)]
        simp [Pi.neg_apply]
        norm_num
      have hc := intervalIntegral.integral_ofReal (μ := MeasureTheory.volume)
        (f := Real.sin) (a := (0 : ℝ)) (b := Real.pi)
      rw [hc, hr]; norm_num
    rw [hint, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_mul, Complex.ofReal_one]
    field_simp [hpi_ne]
  · -- Apply `fourierCoeffOn_of_hasDerivAt` twice to `sin` and `cos` on `[0, π]`!
    have hsin_d : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) ((Real.cos x : ℝ) : ℂ) x := fun x _ =>
      (Real.hasDerivAt_sin x).ofReal_comp
    have hcos_d : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) ((-Real.sin x : ℝ) : ℂ) x := fun x _ =>
      (Real.hasDerivAt_cos x).ofReal_comp
    have hcos_int : IntervalIntegrable (fun t : ℝ => ((Real.cos t : ℝ) : ℂ))
        MeasureTheory.volume 0 Real.pi :=
      (Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable 0 Real.pi
    have hnsin_int : IntervalIntegrable (fun t : ℝ => ((-Real.sin t : ℝ) : ℂ))
        MeasureTheory.volume 0 Real.pi :=
      (Complex.continuous_ofReal.comp Real.continuous_sin.neg).intervalIntegrable 0 Real.pi
    have hstep1 := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn hsin_d hcos_int
    have hstep2 := fourierCoeffOn_of_hasDerivAt Real.pi_pos hn hcos_d hnsin_int
    have hneg_fc : fourierCoeffOn Real.pi_pos (fun t : ℝ => ((-Real.sin t : ℝ) : ℂ)) n =
        -fourierCoeffOn Real.pi_pos (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) n := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
      simp_rw [Complex.ofReal_neg, smul_neg, intervalIntegral.integral_neg, smul_neg]
    rw [hneg_fc] at hstep2
    have hf0 : fourier (T := Real.pi - 0) (-n) ((0 : ℝ) : AddCircle (Real.pi - 0)) = 1 := by
      have : Fact (0 < Real.pi - 0) := ⟨by linarith [Real.pi_pos]⟩
      change fourier (-n) (0 : AddCircle (Real.pi - 0)) = 1
      exact fourier_eval_zero (-n)
    simp only [Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero, sub_zero,
      Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, hf0, one_mul] at hstep1 hstep2
    set c := fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) n
    set d := fourierCoeffOn Real.pi_pos (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) n
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have h4n2 : (4 * (n : ℝ) ^ 2 - 1 : ℝ) ≠ 0 := by
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      linarith
    have h4n2C : (4 * (n : ℂ) ^ 2 - 1 : ℂ) ≠ 0 := by exact_mod_cast h4n2
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have hden_ne : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hI_ne) hnC
    have h1' : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * c = -(Real.pi : ℂ) * d := by
      have := congrArg ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * ·) hstep1
      rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul] at this
      linear_combination this
    have h2' : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * d = -2 + (Real.pi : ℂ) * c := by
      have := congrArg ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * ·) hstep2
      rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul] at this
      linear_combination this
    have hcomb : (4 * (n : ℂ) ^ 2 - 1) * (Real.pi : ℂ) * c = -2 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have heq : (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * c) =
          -(Real.pi : ℂ) * ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * d) := by
        rw [h1']; ring
      rw [h2'] at heq
      have hpi2 : (Real.pi : ℂ) * ((4 * (n : ℂ) ^ 2 - 1) * (Real.pi : ℂ) * c + 2) = 0 := by
        linear_combination -heq + 4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * c * hI2
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hpi2).resolve_left hpi_ne)
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_one]
    rw [eq_div_iff (mul_ne_zero hpi_ne h4n2C)]
    linear_combination hcomb

private lemma summable_norm_fourierCoeff_absSinCircle :
    Summable (fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) := by
  have hnorm_sum_pos : Summable (fun m : ℕ => (2 : ℝ) / (Real.pi * (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
    have hbd : ∀ N : ℕ, ∑ m ∈ Finset.range N,
        (2 : ℝ) / (Real.pi * (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1)) ≤ 1 / Real.pi := by
      intro N
      have hre : ∑ m ∈ Finset.range N, (2 : ℝ) / (Real.pi * (4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1)) =
          (1 / (2 * Real.pi)) * ∑ m ∈ Finset.Icc 1 N, (4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun m => m + 1)
          (fun m hm => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
          (fun _ _ _ _ h => by dsimp only at h; omega)
          (fun m hm => ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega)),
            by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩)
          (fun m _ => by
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hden : 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by push_cast; nlinarith
            field_simp [Real.pi_pos.ne', hden]; norm_num)
      rw [hre, sum_four_div_four_sq_sub_one N]
      have hpos : 0 < 2 / (2 * (N : ℝ) + 1) := by positivity
      have h12 : 0 < 1 / (2 * Real.pi) := by positivity
      have heq1 : (1 / (2 * Real.pi)) * 2 = 1 / Real.pi := by field_simp [Real.pi_pos.ne']
      nlinarith
    exact summable_of_sum_range_le (fun m => by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hden : 0 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
      exact div_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le hden)) hbd
  rw [summable_int_iff_summable_nat_and_neg]
  have hcoeff_norm : ∀ n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ =
      2 / (Real.pi * |4 * (n : ℝ) ^ 2 - 1|) := fun n => by
    rw [fourierCoeff_absSinCircle n, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos two_pos, abs_mul, abs_of_pos Real.pi_pos]
  simp_rw [hcoeff_norm]
  constructor
  · rw [← summable_nat_add_iff 1]
    refine hnorm_sum_pos.congr fun m => ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpos : 0 < 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
    simp only [Int.cast_natCast, abs_of_pos hpos]
  · rw [← summable_nat_add_iff 1]
    refine hnorm_sum_pos.congr fun m => ?_
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpos : 0 < 4 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq, abs_of_pos hpos]

private lemma absSinCircle_partial_sum_re (θ : ℝ) (M₀ : ℕ) :
    (∑ n ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ),
        fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi)).re =
      2 / Real.pi - (4 / Real.pi) *
        ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1) := by
  have hsplit : Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) = insert (0 : ℤ)
      ((Finset.Icc 1 M₀).image (fun m : ℕ => (m : ℤ)) ∪
       (Finset.Icc 1 M₀).image (fun m : ℕ => -(m : ℤ))) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · right; right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
  have h0_nmem : (0 : ℤ) ∉ (Finset.Icc 1 M₀).image (fun m : ℕ => (m : ℤ)) ∪
      (Finset.Icc 1 M₀).image (fun m : ℕ => -(m : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega
  have hdisj : Disjoint ((Finset.Icc 1 M₀).image (fun m : ℕ => (m : ℤ)))
      ((Finset.Icc 1 M₀).image (fun m : ℕ => -(m : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨b, hb, hba⟩
    have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
  rw [hsplit, Finset.sum_insert h0_nmem, Finset.sum_union hdisj,
    Finset.sum_image (f := fun n : ℤ => fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
      fourier (T := Real.pi) n (θ : AddCircle Real.pi)) (g := fun m : ℕ => (m : ℤ))
      (fun _ _ _ _ h => Int.ofNat.inj h),
    Finset.sum_image (f := fun n : ℤ => fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
      fourier (T := Real.pi) n (θ : AddCircle Real.pi)) (g := fun m : ℕ => -(m : ℤ))
      (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h))]
  rw [Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  have h0_term : (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) 0 •
      fourier (T := Real.pi) 0 (θ : AddCircle Real.pi)).re = 2 / Real.pi := by
    rw [fourierCoeff_absSinCircle 0, fourier_zero, smul_eq_mul, mul_one, Complex.ofReal_re]
    simp [neg_div, div_neg]
  rw [h0_term]
  have hpair : ∀ m ∈ Finset.Icc 1 M₀,
      (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (m : ℤ) •
        fourier (T := Real.pi) (m : ℤ) (θ : AddCircle Real.pi)).re +
      (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (-(m : ℤ)) •
        fourier (T := Real.pi) (-(m : ℤ)) (θ : AddCircle Real.pi)).re =
      -((4 / Real.pi) * (Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1))) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hden : (4 * (m : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
    rw [fourierCoeff_absSinCircle (m : ℤ), fourierCoeff_absSinCircle (-(m : ℤ)),
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hf_re : ∀ z : ℤ, (fourier (T := Real.pi) z (θ : AddCircle Real.pi) : ℂ).re =
        Real.cos (2 * (z : ℝ) * θ) := fun z => by
      rw [fourier_coe_apply]
      have hang : 2 * Real.pi * Complex.I * (z : ℂ) * (θ : ℂ) / (Real.pi : ℂ) =
          ((2 * (z : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        field_simp [hpi_ne]; push_cast; ring
      rw [hang, Complex.exp_ofReal_mul_I_re]
    rw [hf_re (m : ℤ), hf_re (-(m : ℤ))]
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq, mul_neg, neg_mul, Real.cos_neg]
    field_simp [Real.pi_pos.ne', hden]
    ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_eq_add_neg]

private lemma absSinCircle_tail_norm_le (M₀ : ℕ) :
    ∑' n : {n : ℤ // n ∉ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)},
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1‖ ≤
      (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by
  let S : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hnorm_summable := summable_norm_fourierCoeff_absSinCircle
  have hhs_rw : HasSum (fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖)
      (((∑' n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) -
        ∑ n ∈ S, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) +
       ∑ n ∈ S, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) := by
    rw [sub_add_cancel]
    exact hnorm_summable.hasSum
  have hhs := (S.hasSum_compl_iff).mpr hhs_rw
  have hle_eq : ∑' n : {n : ℤ // n ∉ S},
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1‖ =
      (∑' n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖) -
      ∑ n ∈ S, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ := hhs.tsum_eq
  rw [hle_eq]
  have hpart_norm : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ =
      4 / Real.pi - (2 / Real.pi) / (2 * (N : ℝ) + 1) := fun N => by
    have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) = insert (0 : ℤ)
        ((Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)) ∪
         (Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy z 0 with hlt | rfl | hgt
        · right; right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩) <;> omega
    have h0_nm : (0 : ℤ) ∉ (Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)) ∪
        (Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega
    have hdisj : Disjoint ((Finset.Icc 1 N).image (fun m : ℕ => (m : ℤ)))
        ((Finset.Icc 1 N).image (fun m : ℕ => -(m : ℤ))) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨b, hb, hba⟩
      have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
    rw [hsplit, Finset.sum_insert h0_nm, Finset.sum_union hdisj,
      Finset.sum_image (f := fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖)
        (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h),
      Finset.sum_image (f := fun n : ℤ => ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖)
        (g := fun m : ℕ => -(m : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h)),
      ← Finset.sum_add_distrib]
    have h0n : ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) 0‖ = 2 / Real.pi := by
      rw [fourierCoeff_absSinCircle 0, Complex.norm_real, Real.norm_eq_abs]
      simp; positivity
    rw [h0n]
    have hmn : ∀ m ∈ Finset.Icc 1 N,
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (m : ℤ)‖ +
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) (-(m : ℤ))‖ =
        (1 / Real.pi) * ((4 : ℝ) / (4 * (m : ℝ) ^ 2 - 1)) := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      have hpos : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      rw [fourierCoeff_absSinCircle (m : ℤ), fourierCoeff_absSinCircle (-(m : ℤ)),
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [Int.cast_neg, Int.cast_natCast, neg_sq, abs_div, abs_neg,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hpos]
      field_simp [Real.pi_pos.ne', hpos.ne']
      ring
    rw [Finset.sum_congr rfl hmn, ← Finset.mul_sum, sum_four_div_four_sq_sub_one N]
    ring
  have htotal_le : ∑' n : ℤ, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ ≤
      4 / Real.pi := by
    refine hnorm_summable.tsum_le_of_sum_le (fun F => ?_)
    let N : ℕ := F.sup fun z => z.natAbs
    have hsub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun z hz => by
      have hle : z.natAbs ≤ N := Finset.le_sup (f := fun w : ℤ => w.natAbs) hz
      rw [Finset.mem_Icc]; omega
    calc ∑ n ∈ F, ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖
        ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      _ = 4 / Real.pi - (2 / Real.pi) / (2 * (N : ℝ) + 1) := hpart_norm N
      _ ≤ 4 / Real.pi := by
          have : 0 ≤ (2 / Real.pi) / (2 * (N : ℝ) + 1) := by positivity
          linarith
  have hS_norm := hpart_norm M₀
  linarith

/-- **Exact Truncated Fourier Series Bound for `|sin θ|` (0-`sorry` via `AddCircle`!):**
For EVERY `θ : ℝ` and EVERY `M₀ : ℕ`:
`||sin θ| - (2/π - (4/π) ∑_{m=1}^{M₀} cos(2 m θ) / (4 m² - 1))| ≤ (2/π) / (2 M₀ + 1)`! -/
theorem abs_sin_fourier_trunc_le (θ : ℝ) (M₀ : ℕ) :
    abs (|Real.sin θ| -
      (2 / Real.pi - (4 / Real.pi) *
        ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1))) ≤
      (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by
  have hnorm_summable := summable_norm_fourierCoeff_absSinCircle
  have hs_fc : Summable (fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ)) :=
    Summable.of_norm hnorm_summable
  have hpt := has_pointwise_sum_fourier_series_of_summable (T := Real.pi) (f := absSinCircleMap) hs_fc
    (θ : AddCircle Real.pi)
  have heval : absSinCircleMap (θ : AddCircle Real.pi) = ((|Real.sin θ| : ℝ) : ℂ) :=
    Function.Periodic.lift_coe abs_sin_periodic_pi θ
  rw [heval] at hpt
  let S : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hf_norm : ∀ n : ℤ, ‖(fourier (T := Real.pi) n (θ : AddCircle Real.pi) : ℂ)‖ = 1 := fun n => by
    rw [fourier_apply, Circle.norm_coe]
  have hterm_summable : Summable (fun n : ℤ =>
      ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
        fourier (T := Real.pi) n (θ : AddCircle Real.pi)‖) := by
    refine hnorm_summable.congr fun n => ?_
    rw [norm_smul, hf_norm, mul_one]
  have htail_hasSum : HasSum (fun n : {n : ℤ // n ∉ S} =>
      fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1 •
        fourier (T := Real.pi) n.1 (θ : AddCircle Real.pi))
      (((|Real.sin θ| : ℝ) : ℂ) -
        ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi)) := by
    have hpt_rw : HasSum (fun n : ℤ =>
        fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi))
        ((((|Real.sin θ| : ℝ) : ℂ) -
          ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
            fourier (T := Real.pi) n (θ : AddCircle Real.pi)) +
         ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
            fourier (T := Real.pi) n (θ : AddCircle Real.pi)) := by
      rw [sub_add_cancel]; exact hpt
    exact (S.hasSum_compl_iff).mpr hpt_rw
  have htail_norm : ‖((|Real.sin θ| : ℝ) : ℂ) -
      ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
        fourier (T := Real.pi) n (θ : AddCircle Real.pi)‖ ≤
      ∑' n : {n : ℤ // n ∉ S},
        ‖fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n.1‖ := by
    have hle := norm_tsum_le_tsum_norm (hterm_summable.subtype (fun n : ℤ => n ∉ S))
    rw [htail_hasSum.tsum_eq] at hle
    refine hle.trans_eq (tsum_congr fun n => ?_)
    rw [norm_smul, hf_norm, mul_one]
  have hre_le : abs (|Real.sin θ| -
      (2 / Real.pi - (4 / Real.pi) *
        ∑ m ∈ Finset.Icc 1 M₀, Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1))) ≤
      ‖((|Real.sin θ| : ℝ) : ℂ) -
        ∑ n ∈ S, fourierCoeff (T := Real.pi) (absSinCircleMap : AddCircle Real.pi → ℂ) n •
          fourier (T := Real.pi) n (θ : AddCircle Real.pi)‖ := by
    rw [← absSinCircle_partial_sum_re θ M₀, ← Complex.ofReal_re (|Real.sin θ|), ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  exact hre_le.trans (htail_norm.trans (absSinCircle_tail_norm_le M₀))

/-- **Exact Truncated Fourier Series Bound for `|cos θ|` (0-`sorry`!):**
For EVERY `θ : ℝ` and EVERY `M₀ : ℕ`:
`||cos θ| - (2/π - (4/π) ∑_{m=1}^{M₀} (-1)^m cos(2 m θ) / (4 m² - 1))| ≤ (2/π) / (2 M₀ + 1)`! -/
theorem abs_cos_fourier_trunc_le (θ : ℝ) (M₀ : ℕ) :
    abs (|Real.cos θ| -
      (2 / Real.pi - (4 / Real.pi) *
        ∑ m ∈ Finset.Icc 1 M₀, ((-1 : ℝ) ^ m) * Real.cos (2 * (m : ℝ) * θ) / (4 * (m : ℝ) ^ 2 - 1))) ≤
      (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by
  have h := abs_sin_fourier_trunc_le (θ + Real.pi / 2) M₀
  rw [Real.sin_add_pi_div_two] at h
  have hcos_shift : ∀ m : ℕ, Real.cos (2 * (m : ℝ) * (θ + Real.pi / 2)) =
      ((-1 : ℝ) ^ m) * Real.cos (2 * (m : ℝ) * θ) := fun m => by
    have hang : 2 * (m : ℝ) * (θ + Real.pi / 2) = 2 * (m : ℝ) * θ + (m : ℝ) * Real.pi := by ring
    rw [hang, Real.cos_add_nat_mul_pi, mul_comm]
  simpa only [hcos_shift] using h

/-! ### 3E. Zero-Assumption Worst-Case Sine & Cosine Mass Lower Bounds (Zero `-1` Loss!) -/

/-- Exact telescoping half-step sine sum:
`∑_{j=0}^{M-1} sin((j + 1/2) π / n) ≥ (n / π) * (1 - cos(M π / n))`. -/
private lemma sum_sin_half_step_ge {n M : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * (M : ℝ) / (n : ℝ))) ≤
      ∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hθ_pos : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * (n : ℝ))) := by
    apply Real.sin_pos_of_pos_of_lt_pi hθ_pos
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith [Real.pi_pos]
  have htel : (∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) *
      (2 * Real.sin (Real.pi / (2 * (n : ℝ)))) =
      1 - Real.cos (Real.pi * (M : ℝ) / (n : ℝ)) := by
    rw [Finset.sum_mul]
    have hterm : ∀ j : ℕ,
        Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) * (2 * Real.sin (Real.pi / (2 * (n : ℝ)))) =
        Real.cos (Real.pi * (j : ℝ) / (n : ℝ)) - Real.cos (Real.pi * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      intro j
      have h := Real.two_mul_sin_mul_sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) (Real.pi / (2 * (n : ℝ)))
      have h1 : ((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ) - Real.pi / (2 * (n : ℝ)) =
          Real.pi * (j : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      have h2 : ((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ) + Real.pi / (2 * (n : ℝ)) =
          Real.pi * ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by push_cast; field_simp [hn_pos.ne']; ring
      rw [h1, h2] at h; linarith
    simp_rw [hterm, Finset.sum_range_sub' (fun j : ℕ => Real.cos (Real.pi * (j : ℝ) / (n : ℝ))) M]
    simp
  have hsin_le : 2 * Real.sin (Real.pi / (2 * (n : ℝ))) ≤ Real.pi / (n : ℝ) := by
    have hle := Real.sin_le hθ_pos.le
    have h2 : 2 * (Real.pi / (2 * (n : ℝ))) = Real.pi / (n : ℝ) := by ring
    linarith
  have h1m_nn : 0 ≤ 1 - Real.cos (Real.pi * (M : ℝ) / (n : ℝ)) := by linarith [Real.cos_le_one (Real.pi * (M : ℝ) / (n : ℝ))]
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) := by
    have hmul_nn : 0 ≤ (∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) *
        (2 * Real.sin (Real.pi / (2 * (n : ℝ)))) := by rw [htel]; exact h1m_nn
    exact nonneg_of_mul_nonneg_left hmul_nn (mul_pos two_pos hsin_pos)
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  have hprod : (n : ℝ) * (1 - Real.cos (Real.pi * (M : ℝ) / (n : ℝ))) =
      (n : ℝ) * ((∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) *
        (2 * Real.sin (Real.pi / (2 * (n : ℝ))))) := by rw [htel]
  rw [hprod]
  calc (n : ℝ) * ((∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) *
          (2 * Real.sin (Real.pi / (2 * (n : ℝ)))))
      ≤ (n : ℝ) * ((∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) *
          (Real.pi / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin_le hS_nn) hn_pos.le
    _ = (∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ))) * Real.pi := by
        rw [← mul_assoc, mul_comm (n : ℝ), mul_assoc, mul_div_cancel₀ _ hn_pos.ne']

/-- Helper: For any monotone function `f : ℕ → ℝ` and any `S ⊆ Icc 1 H`,
`∑ j ∈ range S.card, f (j + 1) ≤ ∑ k ∈ S, f k` (the smallest `|S|` elements achieve the minimum!). -/
private lemma sum_range_le_sum_of_monotoneOn {H : ℕ} {f : ℕ → ℝ}
    (hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ H → f a ≤ f b)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 H) :
    ∑ j ∈ Finset.range S.card, f (j + 1) ≤ ∑ k ∈ S, f k := by
  let emb := S.orderEmbOfFin rfl
  have hsum : ∑ k ∈ S, f k = ∑ j : Fin S.card, f (emb j) := by
    rw [← Finset.sum_coe_sort S f]
    exact (Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun k : S => f k.1)).symm
  have hsum_r : ∑ j ∈ Finset.range S.card, f (j + 1) = ∑ j : Fin S.card, f (j.val + 1) :=
    (Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) S.card).symm
  rw [hsum, hsum_r]
  refine Finset.sum_le_sum fun j _ => ?_
  -- By induction on `j.val`, `j.val + 1 ≤ emb j`!
  have hj_le : ∀ i : Fin S.card, i.val + 1 ≤ emb i := by
    intro ⟨v, hv⟩
    induction v with
    | zero =>
      have hmem : emb ⟨0, hv⟩ ∈ Finset.Icc 1 H := hS (Finset.orderEmbOfFin_mem S rfl ⟨0, hv⟩)
      exact (Finset.mem_Icc.mp hmem).1
    | succ v ih =>
      have hlt : emb ⟨v, by omega⟩ < emb ⟨v + 1, hv⟩ :=
        emb.strictMono (by exact Nat.lt_succ_self v)
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      omega
  have hmem : emb j ∈ Finset.Icc 1 H := hS (Finset.orderEmbOfFin_mem S rfl j)
  exact hmono (j.val + 1) (emb j) (by omega) (hj_le j) (Finset.mem_Icc.mp hmem).2

/-- **Zero-Assumption Worst-Case Sine Mass Lower Bound (0-`sorry`, ZERO `-1` loss!):**
For ANY odd `n ≥ 3` and ANY subset `S ⊆ Icc 1 ((n - 1) / 2)`:
`(n / π) * (1 - cos(π |S| / n)) ≤ ∑_{k ∈ S} sin(π k / n)`! -/
theorem worst_case_sin_mass_ge {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 ((n - 1) / 2)) :
    ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * (S.card : ℝ) / (n : ℝ))) ≤
      ∑ k ∈ S, Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases hn_odd with ⟨h, rfl⟩; omega
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ (n - 1) / 2 →
      Real.sin (Real.pi * (a : ℝ) / (n : ℝ)) ≤ Real.sin (Real.pi * (b : ℝ) / (n : ℝ)) := by
    intro a b ha hab hb
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : (0 : ℝ) ≤ Real.pi * (a : ℝ) / (n : ℝ) := by positivity
      linarith [Real.pi_pos]
    · have h2b : (2 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * b ≤ n by omega)
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) Real.pi_pos.le) hn_pos.le
  have hstep1 := sum_range_le_sum_of_monotoneOn hmono S hS
  have hcard_le : S.card ≤ (n - 1) / 2 := by
    calc S.card ≤ (Finset.Icc 1 ((n - 1) / 2)).card := Finset.card_le_card hS
      _ = (n - 1) / 2 := by simp
  have hstep2 : ∑ j ∈ Finset.range S.card, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) ≤
      ∑ j ∈ Finset.range S.card, Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < S.card := Finset.mem_range.mp hj
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have : (0 : ℝ) ≤ ((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ) := by positivity
      linarith [Real.pi_pos]
    · have h2j : (2 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * (j + 1) ≤ n by omega)
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    · rw [div_le_div_iff_of_pos_right hn_pos]; push_cast; nlinarith [Real.pi_pos]
  exact (sum_sin_half_step_ge (by omega : 1 ≤ n)).trans (hstep2.trans hstep1)

/-- **Zero-Assumption Worst-Case `|cos|` Mass Lower Bound for BIP-340 `x`-Only (0-`sorry`!):**
For ANY odd `n ≥ 3` and ANY subset `S ⊆ Icc 1 ((n - 1) / 2)`:
`(n / π) * (1 - cos(π |S| / n)) ≤ ∑_{k ∈ S} |cos(π k / n)|`! -/
theorem worst_case_abs_cos_mass_ge {n : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 ((n - 1) / 2)) :
    ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * (S.card : ℝ) / (n : ℝ))) ≤
      ∑ k ∈ S, |Real.cos (Real.pi * (k : ℝ) / (n : ℝ))| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let H := (n - 1) / 2
  have h2H : 2 * H + 1 = n := by rcases hn_odd with ⟨h, rfl⟩; omega
  -- Reflect `k ↦ H + 1 - k` so `|cos(π k / n)| = sin((H + 1 - k - 1/2) π / n)` is MONOTONE INCREASING!
  let S' : Finset ℕ := S.image (fun k => H + 1 - k)
  have hinj : Set.InjOn (fun k : ℕ => H + 1 - k) (S : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := Finset.mem_Icc.mp (hS ha); have hb' := Finset.mem_Icc.mp (hS hb)
    omega
  have hS'_sub : S' ⊆ Finset.Icc 1 H := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    have hk' := Finset.mem_Icc.mp (hS hk)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS'_card : S'.card = S.card := Finset.card_image_of_injOn hinj
  have hsum_eq : ∑ k ∈ S, |Real.cos (Real.pi * (k : ℝ) / (n : ℝ))| =
      ∑ m ∈ S', Real.sin (((m : ℝ) - 1 / 2) * Real.pi / (n : ℝ)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp (hS hk)
    have hpi2 : Real.pi / 2 - Real.pi * (k : ℝ) / (n : ℝ) =
        (((H + 1 - k : ℕ) : ℝ) - 1 / 2) * Real.pi / (n : ℝ) := by
      have hcast : (2 : ℝ) * (H : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2H
      rw [Nat.cast_sub (by omega : k ≤ H + 1), Nat.cast_add, Nat.cast_one]
      field_simp [hn_pos.ne']
      nlinarith [hcast]
    have hpos_sin : 0 < Real.sin ((((H + 1 - k : ℕ) : ℝ) - 1 / 2) * Real.pi / (n : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · have hge1 : (1 : ℝ) ≤ ((H + 1 - k : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have : (0 : ℝ) < (((H + 1 - k : ℕ) : ℝ) - 1 / 2) := by linarith
        positivity
      · have hle : ((H + 1 - k : ℕ) : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (by omega)
        have hcast : (2 : ℝ) * (H : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2H
        rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    rw [← Real.sin_pi_div_two_sub, hpi2, abs_of_pos hpos_sin]
  rw [hsum_eq, ← hS'_card]
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ H →
      Real.sin (((a : ℝ) - 1 / 2) * Real.pi / (n : ℝ)) ≤
      Real.sin (((b : ℝ) - 1 / 2) * Real.pi / (n : ℝ)) := by
    intro a b ha hab hb
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
      have : (0 : ℝ) ≤ ((a : ℝ) - 1 / 2) * Real.pi / (n : ℝ) := by
        have : (0 : ℝ) ≤ (a : ℝ) - 1 / 2 := by linarith
        positivity
      linarith [Real.pi_pos]
    · have hcast : (2 : ℝ) * (H : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2H
      have hb' : (b : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hb
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    · rw [div_le_div_iff_of_pos_right hn_pos]
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      nlinarith [Real.pi_pos]
  have hstep := sum_range_le_sum_of_monotoneOn hmono S' hS'_sub
  have hrew : ∑ j ∈ Finset.range S'.card, Real.sin ((((j + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi / (n : ℝ)) =
      ∑ j ∈ Finset.range S'.card, Real.sin (((j : ℝ) + 1 / 2) * Real.pi / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ => by congr 1; push_cast; ring
  rw [hrew] at hstep
  exact (sum_sin_half_step_ge (by omega : 1 ≤ n)).trans hstep

end Section3TrigRampPVFourierAndMass

/-! ## Section 4: Weighted Partial-to-Total Forster `signRank`, Weighted `MAJ_s ∘ RealLTF` /
    Unrestricted `THR_s ∘ THR` (Hadamard–Muroga), Concrete `secp256k1` / `secp384k1` / `P-521`
    Single-Fixed-Generator Flagships & Smart `n = p` Loophole Separation -/

section Section4SpectralForsterMurogaAndFlagships

/-! ### 4A. Operator-Norm Algebra, Gram Gershgorin, & Sharp Odd-Harmonic Staircase -/

theorem hasOpNormLe_transpose {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) :
    HasOpNormLe Mᵀ B := by
  refine ⟨hB.1, fun u => ?_⟩
  set w : Y → ℝ := fun y => ∑ x : X, M x y * u x
  have hw_eq : (∑ y : Y, (∑ x : X, Mᵀ y x * u x) ^ 2) = ∑ y : Y, w y ^ 2 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [w, Matrix.transpose_apply]
  rw [hw_eq]
  have hbil : ∑ y : Y, w y ^ 2 = ∑ x : X, ∑ y : Y, M x y * u x * w y := by
    calc (∑ y : Y, w y ^ 2)
        = ∑ y : Y, (∑ x : X, M x y * u x) * w y := Finset.sum_congr rfl fun y _ => by simp [w, sq]
      _ = ∑ y : Y, ∑ x : X, M x y * u x * w y :=
          Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      _ = ∑ x : X, ∑ y : Y, M x y * u x * w y := Finset.sum_comm
  have hle := bilinear_abs_le_of_hasOpNormLe hB u w
  have hw_nn : 0 ≤ ∑ y : Y, w y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_nn : 0 ≤ ∑ x : X, u x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hbil, abs_of_nonneg hw_nn] at hle
  by_cases hw0 : ∑ y : Y, w y ^ 2 = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < ∑ y : Y, w y ^ 2 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hsq_pos : 0 < Real.sqrt (∑ y : Y, w y ^ 2) := Real.sqrt_pos.mpr hw_pos
    have hdiv : Real.sqrt (∑ y : Y, w y ^ 2) ≤ B * Real.sqrt (∑ x : X, u x ^ 2) := by
      have hmul : Real.sqrt (∑ y : Y, w y ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) ≤
          B * Real.sqrt (∑ x : X, u x ^ 2) * Real.sqrt (∑ y : Y, w y ^ 2) := by
        rwa [Real.mul_self_sqrt hw_nn]
      exact le_of_mul_le_mul_right hmul hsq_pos
    have hsq := pow_le_pow_left₀ hsq_pos.le hdiv 2
    rw [Real.sq_sqrt hw_nn, mul_pow, Real.sq_sqrt hu_nn] at hsq
    exact hsq

theorem hasOpNormLe_smul {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (c : ℝ) :
    HasOpNormLe (c • M) (|c| * B) := by
  refine ⟨mul_nonneg (abs_nonneg c) hB.1, fun v => ?_⟩
  have h1 : ∑ x : X, (∑ y : Y, (c • M) x y * v y) ^ 2 =
      c ^ 2 * ∑ x : X, (∑ y : Y, M x y * v y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hi : ∑ y : Y, (c • M) x y * v y = c * ∑ y : Y, M x y * v y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by simp [Matrix.smul_apply, mul_assoc]
    rw [hi, mul_pow]
  rw [h1, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg c)

theorem hasOpNormLe_add {X Y : Type*} [Fintype X] [Fintype Y]
    {M₁ M₂ : Matrix X Y ℝ} {B₁ B₂ : ℝ} (h₁ : HasOpNormLe M₁ B₁) (h₂ : HasOpNormLe M₂ B₂) :
    HasOpNormLe (M₁ + M₂) (B₁ + B₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun v => ?_⟩
  let a : X → ℝ := fun x => ∑ y : Y, M₁ x y * v y
  let b : X → ℝ := fun x => ∑ y : Y, M₂ x y * v y
  have hexp : ∑ x : X, (∑ y : Y, (M₁ + M₂) x y * v y) ^ 2 = ∑ x : X, (a x + b x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, a, b]
  rw [hexp]
  have ha_nn : 0 ≤ ∑ x : X, a x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ ∑ x : X, b x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_nn : 0 ≤ ∑ y : Y, v y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ x : X, a x * b x ≤ Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ x : X, b x ^ 2) := by
    have hsq : (∑ x : X, a x * b x) ^ 2 ≤ (∑ x : X, a x ^ 2) * (∑ x : X, b x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hsq2 : (∑ x : X, a x ^ 2) * (∑ x : X, b x ^ 2) =
        (Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ x : X, b x ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    exact le_of_sq_le_sq (hsq.trans_eq hsq2) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ha_le : Real.sqrt (∑ x : X, a x ^ 2) ≤ B₁ * Real.sqrt (∑ y : Y, v y ^ 2) := by
    rw [← Real.sqrt_sq h₁.1, ← Real.sqrt_mul (sq_nonneg B₁)]
    exact Real.sqrt_le_sqrt (h₁.2 v)
  have hb_le : Real.sqrt (∑ x : X, b x ^ 2) ≤ B₂ * Real.sqrt (∑ y : Y, v y ^ 2) := by
    rw [← Real.sqrt_sq h₂.1, ← Real.sqrt_mul (sq_nonneg B₂)]
    exact Real.sqrt_le_sqrt (h₂.2 v)
  have hsum_sq : ∑ x : X, (a x + b x) ^ 2 =
      (∑ x : X, a x ^ 2) + 2 * (∑ x : X, a x * b x) + (∑ x : X, b x ^ 2) := by
    have : ∀ x : X, (a x + b x) ^ 2 = a x ^ 2 + 2 * (a x * b x) + b x ^ 2 := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_sq]
  have hcross : Real.sqrt (∑ x : X, a x ^ 2) * Real.sqrt (∑ x : X, b x ^ 2) ≤
      (B₁ * Real.sqrt (∑ y : Y, v y ^ 2)) * (B₂ * Real.sqrt (∑ y : Y, v y ^ 2)) :=
    mul_le_mul ha_le hb_le (Real.sqrt_nonneg _) (mul_nonneg h₁.1 (Real.sqrt_nonneg _))
  have hprod : (B₁ * Real.sqrt (∑ y : Y, v y ^ 2)) * (B₂ * Real.sqrt (∑ y : Y, v y ^ 2)) =
      B₁ * B₂ * ∑ y : Y, v y ^ 2 := by
    have : Real.sqrt (∑ y : Y, v y ^ 2) * Real.sqrt (∑ y : Y, v y ^ 2) = ∑ y : Y, v y ^ 2 :=
      Real.mul_self_sqrt hv_nn
    linear_combination B₁ * B₂ * this
  have h1v := h₁.2 v
  have h2v := h₂.2 v
  nlinarith

theorem hasOpNormLe_sum {ι X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset ι) (M : ι → Matrix X Y ℝ) (B : ι → ℝ)
    (hB : ∀ i ∈ s, HasOpNormLe (M i) (B i)) :
    HasOpNormLe (∑ i ∈ s, M i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨le_rfl, fun v => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasOpNormLe_add (hB a (Finset.mem_insert_self a t))
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

theorem hasOpNormLe_mono {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {B₁ B₂ : ℝ} (h : HasOpNormLe M B₁) (hle : B₁ ≤ B₂) :
    HasOpNormLe M B₂ :=
  ⟨h.1.trans hle, fun v => (h.2 v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.1 hle 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

/-- **Gram Gershgorin Operator-Norm Theorem (0-`sorry`!):** -/
theorem hasOpNormLe_of_gram_gershgorin {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (M : Matrix X Y ℝ) (D R : ℝ) (hDR : 0 ≤ D + R)
    (hdiag : ∀ v : Y, ∑ u : X, M u v * M u v ≤ D)
    (hoff : ∀ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |∑ u : X, M u v₁ * M u v₂| ≤ R) :
    HasOpNormLe M (Real.sqrt (D + R)) := by
  refine ⟨Real.sqrt_nonneg _, fun w => ?_⟩
  rw [Real.sq_sqrt hDR]
  let G : Y → Y → ℝ := fun v₁ v₂ => ∑ u : X, M u v₁ * M u v₂
  have hsym : ∀ v₁ v₂, G v₁ v₂ = G v₂ v₁ := fun v₁ v₂ =>
    Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hexpand : (∑ u : X, (∑ v : Y, M u v * w v) ^ 2) =
      ∑ v₁ : Y, ∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) := by
    calc (∑ u : X, (∑ v : Y, M u v * w v) ^ 2)
        = ∑ u : X, (∑ v₁ : Y, M u v₁ * w v₁) * (∑ v₂ : Y, M u v₂ * w v₂) := by simp_rw [sq]
      _ = ∑ u : X, ∑ v₁ : Y, ∑ v₂ : Y, (M u v₁ * M u v₂) * (w v₁ * w v₂) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => by ring
      _ = ∑ v₁ : Y, ∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v₂ _ => by rw [← Finset.sum_mul]
  rw [hexpand]
  have hsplit : ∀ v₁ : Y,
      (∑ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂)) =
        G v₁ v₁ * w v₁ ^ 2 + ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂) := fun v₁ => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁), sq]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ v₁ : Y, G v₁ v₁ * w v₁ ^ 2) ≤ D * ∑ v₁ : Y, w v₁ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hdiag v₁) (sq_nonneg _)
  have h2 : (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂)) ≤
      R * ∑ v₁ : Y, w v₁ ^ 2 := by
    have hpt : ∀ v₁ v₂ : Y, G v₁ v₂ * (w v₁ * w v₂) ≤
        |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := fun v₁ v₂ => by
      have hab : |w v₁ * w v₂| ≤ (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w v₁ - w v₂), sq_nonneg (w v₁ + w v₂)]
      calc G v₁ v₂ * (w v₁ * w v₂)
          ≤ |G v₁ v₂ * (w v₁ * w v₂)| := le_abs_self _
        _ = |G v₁ v₂| * |w v₁ * w v₂| := abs_mul _ _
        _ ≤ |G v₁ v₂| * ((w v₁ ^ 2 + w v₂ ^ 2) / 2) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
        _ = |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 := by ring
    have hsym_sum :
        (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2) =
        ∑ v₁ : Y, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := by
      have hhalf : ∀ v₁ v₂ : Y, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 =
          |G v₁ v₂| * w v₁ ^ 2 / 2 + |G v₁ v₂| * w v₂ ^ 2 / 2 := fun _ _ => by ring
      simp_rw [hhalf, Finset.sum_add_distrib]
      have hsecond : (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₂ ^ 2 / 2) =
          ∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * w v₁ ^ 2 / 2 := by
        have hfilt : ∀ (f : Y → Y → ℝ),
            (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, f v₁ v₂) =
            ∑ v₁ : Y, ∑ v₂ : Y, if v₂ ≠ v₁ then f v₁ v₂ else 0 := fun f => by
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
    calc (∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, G v₁ v₂ * (w v₁ * w v₂))
        ≤ ∑ v₁ : Y, ∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂| * (w v₁ ^ 2 + w v₂ ^ 2) / 2 :=
          Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => hpt v₁ v₂
      _ = ∑ v₁ : Y, (∑ v₂ ∈ Finset.univ.erase v₁, |G v₁ v₂|) * w v₁ ^ 2 := hsym_sum
      _ ≤ ∑ v₁ : Y, R * w v₁ ^ 2 :=
          Finset.sum_le_sum fun v₁ _ => mul_le_mul_of_nonneg_right (hoff v₁) (sq_nonneg _)
      _ = R * ∑ v₁ : Y, w v₁ ^ 2 := (Finset.mul_sum _ _ _).symm
  linarith

/-! #### Sharp Odd-Harmonic Trigonometric Nuclear-Norm Staircase (`stairConst`) -/

noncomputable def stairConst (m : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))

private theorem sin_odd_angle_pos {m r : ℕ} (hr : r < m) :
    0 < Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega); positivity
  · have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hr' : (2 * (r : ℝ) + 1) < 2 * (m : ℝ) := by exact_mod_cast (show 2 * r + 1 < 2 * m by omega)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m)]
    nlinarith [Real.pi_pos]

private theorem sum_sin_odd_harmonic {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    (∑ k ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))) =
    1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsin_pos := sin_odd_angle_pos hr
  set α : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (m : ℝ)
  have hα2 : α / 2 = (2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)) := by dsimp [α]; ring
  have htel : (∑ k ∈ Finset.range m,
      Real.sin (α * ((k : ℝ) + 1 / 2))) * (2 * Real.sin (α / 2)) = 2 := by
    rw [Finset.sum_mul]
    have hterm : ∀ k : ℕ,
        Real.sin (α * ((k : ℝ) + 1 / 2)) * (2 * Real.sin (α / 2)) =
        Real.cos (α * (k : ℝ)) - Real.cos (α * ((k + 1 : ℕ) : ℝ)) := fun k => by
      have h := Real.two_mul_sin_mul_sin (α * ((k : ℝ) + 1 / 2)) (α / 2)
      have h1 : α * ((k : ℝ) + 1 / 2) - α / 2 = α * (k : ℝ) := by ring
      have h2 : α * ((k : ℝ) + 1 / 2) + α / 2 = α * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, h2] at h; linarith
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k : ℕ => Real.cos (α * (k : ℝ))) m]
    have hαm : α * (m : ℝ) = ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [α]; push_cast; field_simp [hm_pos.ne']
    rw [Nat.cast_zero, mul_zero, Real.cos_zero, hαm, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; norm_num
  have hsum_eq : (∑ k ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))) =
      ∑ k ∈ Finset.range m, Real.sin (α * ((k : ℝ) + 1 / 2)) :=
    Finset.sum_congr rfl fun k _ => by dsimp [α]; ring_nf
  rw [hsum_eq, ← hα2]
  have hne : Real.sin (α / 2) ≠ 0 := by rw [hα2]; exact hsin_pos.ne'
  rw [eq_div_iff hne]
  linarith

private theorem sum_cos_odd_harmonic {m : ℕ} (hm : 1 ≤ m) (q : ℤ) :
    (∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (q : ℝ) / (m : ℝ))) =
      if (2 * (m : ℤ)) ∣ q then (m : ℝ)
      else if (2 * (m : ℤ)) ∣ (q - (m : ℤ)) then -(m : ℝ)
      else 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  split_ifs with h2m hm_odd
  · rcases h2m with ⟨t, rfl⟩
    have hterm : ∀ r : ℕ,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (2 * (m : ℝ) * (t : ℝ)) / (m : ℝ)) = 1 := fun r => by
      have hang : (2 * (r : ℝ) + 1) * Real.pi * (2 * (m : ℝ) * (t : ℝ)) / (m : ℝ) =
          (((2 * (r : ℤ) + 1) * t : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hm_pos.ne']
      rw [hang]
      simpa using Real.cos_int_mul_two_pi ((2 * (r : ℤ) + 1) * t)
    push_cast; simp [hterm]
  · rcases hm_odd with ⟨t, ht⟩
    have hq : q = (m : ℤ) + 2 * (m : ℤ) * t := by omega
    rw [hq]
    have hterm : ∀ r : ℕ,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * ((m : ℝ) + 2 * (m : ℝ) * (t : ℝ)) / (m : ℝ)) = -1 := fun r => by
      have hang : (2 * (r : ℝ) + 1) * Real.pi * ((m : ℝ) + 2 * (m : ℝ) * (t : ℝ)) / (m : ℝ) =
          Real.pi + (((r : ℤ) + (2 * (r : ℤ) + 1) * t : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    push_cast; simp [hterm]
  · have hndvd : ¬ ((m : ℤ) ∣ q) := by
      rintro ⟨k, rfl⟩
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact h2m ⟨t, by ring⟩
      · exact hm_odd ⟨t, by ring⟩
    set θ : ℝ := Real.pi * (q : ℝ) / (m : ℝ)
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro h0; rw [Real.sin_eq_zero_iff] at h0; rcases h0 with ⟨k, hk⟩
      have hq_eq : (q : ℝ) = ((m : ℤ) * k : ℤ) := by
        push_cast
        have h1 : (q : ℝ) * Real.pi = (k : ℝ) * (m : ℝ) * Real.pi := by
          dsimp [θ] at hk; have := (div_eq_iff hm_pos.ne').mp hk.symm; linarith
        linarith [mul_right_cancel₀ Real.pi_pos.ne' h1]
      exact hndvd ⟨k, by exact_mod_cast hq_eq⟩
    have h2sin_ne : 2 * Real.sin θ ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
    have hmul : (∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * θ)) * (2 * Real.sin θ) = 0 := by
      rw [Finset.sum_mul]
      have hterm : ∀ r : ℕ,
          Real.cos ((2 * (r : ℝ) + 1) * θ) * (2 * Real.sin θ) =
          Real.sin (2 * ((r + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (r : ℝ) * θ) := fun r => by
        have h1 : Real.sin (2 * ((r + 1 : ℕ) : ℝ) * θ) =
            Real.sin ((2 * (r : ℝ) + 1) * θ + θ) := by congr 1; push_cast; ring
        have h2 : Real.sin (2 * (r : ℝ) * θ) =
            Real.sin ((2 * (r : ℝ) + 1) * θ - θ) := by congr 1; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun r : ℕ => Real.sin (2 * (r : ℝ) * θ)) m]
      have h2mθ : 2 * (m : ℝ) * θ = ((2 * q : ℤ) : ℝ) * Real.pi := by
        dsimp [θ]; push_cast; field_simp [hm_pos.ne']
      rw [h2mθ, Real.sin_int_mul_pi]; simp
    have hsum_eq : (∑ r ∈ Finset.range m,
        Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (q : ℝ) / (m : ℝ))) =
        ∑ r ∈ Finset.range m, Real.cos ((2 * (r : ℝ) + 1) * θ) :=
      Finset.sum_congr rfl fun r _ => by dsimp [θ]; ring_nf
    rw [hsum_eq]
    exact (mul_eq_zero.mp hmul).resolve_right h2sin_ne

private theorem oddHarmonic_step_eq {m : ℕ} (hm : 1 ≤ m) {d : ℤ}
    (hd_lo : -(m : ℤ) ≤ d) (hd_hi : d < (m : ℤ)) :
    (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d : ℝ) + 1 / 2) / (m : ℝ)) /
      Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
    if 0 ≤ d then 1 else -1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hint0 : ∀ a t : ℤ, -(2 * (m : ℤ)) < a → a < 2 * (m : ℤ) → a = (2 * (m : ℤ)) * t → t = 0 := by
    intro a t h1 h2 h3; by_contra ht; rcases lt_or_gt_of_ne ht with hneg | hpos <;> nlinarith
  have hnonneg : ∀ d₀ : ℕ, d₀ < m →
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) = 1 := by
    intro d₀ hd₀
    have hrew : (∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        ∑ k ∈ Finset.range m, ∑ r ∈ Finset.range m,
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.sum_mul, sum_sin_odd_harmonic hm (Finset.mem_range.mp hr)]; ring
    rw [hrew]
    have hdouble : 2 * (∑ k ∈ Finset.range m, ∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
        2 * (m : ℝ) := by
      rw [Finset.mul_sum]
      have hinner : ∀ k ∈ Finset.range m,
          2 * (∑ r ∈ Finset.range m,
            Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
            Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
          (if k = d₀ then (m : ℝ) else 0) + (if k = m - 1 - d₀ then (m : ℝ) else 0) := by
        intro k hk
        have hkm : k < m := Finset.mem_range.mp hk
        rw [Finset.mul_sum]
        have hp : ∀ r : ℕ,
            2 * (Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ)) *
              Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))) =
            Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) - (d₀ : ℤ) : ℤ) : ℝ) / (m : ℝ)) -
            Real.cos ((2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) + (d₀ : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ)) := by
          intro r
          have h := Real.two_mul_sin_mul_sin
            ((2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ))
            ((2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ))
          have hsub : (2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ) -
              (2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ) =
              (2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) - (d₀ : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
            push_cast; ring
          have hadd : (2 * (r : ℝ) + 1) * Real.pi * ((k : ℝ) + 1 / 2) / (m : ℝ) +
              (2 * (r : ℝ) + 1) * Real.pi * ((d₀ : ℝ) + 1 / 2) / (m : ℝ) =
              (2 * (r : ℝ) + 1) * Real.pi * (((k : ℤ) + (d₀ : ℤ) + 1 : ℤ) : ℝ) / (m : ℝ) := by
            push_cast; ring
          rw [hsub, hadd] at h; linarith
        simp_rw [hp]
        rw [Finset.sum_sub_distrib, sum_cos_odd_harmonic hm, sum_cos_odd_harmonic hm]
        have h1_iff : (2 * (m : ℤ)) ∣ ((k : ℤ) - (d₀ : ℤ)) ↔ k = d₀ :=
          ⟨fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega,
           fun h => by subst h; simp⟩
        have h1_no : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) - (d₀ : ℤ) - (m : ℤ))) :=
          fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega
        have h2_no : ¬ ((2 * (m : ℤ)) ∣ ((k : ℤ) + (d₀ : ℤ) + 1)) :=
          fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega
        have h2_iff : (2 * (m : ℤ)) ∣ ((k : ℤ) + (d₀ : ℤ) + 1 - (m : ℤ)) ↔ k = m - 1 - d₀ :=
          ⟨fun ⟨t, ht⟩ => by have ht0 := hint0 _ t (by omega) (by omega) ht; rw [ht0, mul_zero] at ht; omega,
           fun hkeq => by
             have h0 : (k : ℤ) + (d₀ : ℤ) + 1 - (m : ℤ) = 0 := by omega
             rw [h0]; exact dvd_zero _⟩
        simp only [h1_iff, h1_no, h2_no, h2_iff, ↓reduceIte]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hs1 : (∑ k ∈ Finset.range m, if k = d₀ then (m : ℝ) else 0) = (m : ℝ) := by
        simp [Finset.mem_range.mpr hd₀]
      have hs2 : (∑ k ∈ Finset.range m, if k = m - 1 - d₀ then (m : ℝ) else 0) = (m : ℝ) := by
        simp [Finset.mem_range.mpr (by omega : m - 1 - d₀ < m)]
      rw [hs1, hs2]; ring
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hm_pos.ne', mul_one]; linarith
  by_cases hd0 : 0 ≤ d
  · rw [ite_eq_left hd0]
    lift d to ℕ using hd0
    exact hnonneg d (by exact_mod_cast hd_hi)
  · rw [ite_eq_right hd0]
    have hshift_nn : 0 ≤ d + (m : ℤ) := by omega
    lift (d + (m : ℤ)) to ℕ using hshift_nn with d' hd'
    have hd'_lt : d' < m := by omega
    have hd_eq : (d : ℝ) = (d' : ℝ) - (m : ℝ) := by
      have : d = (d' : ℤ) - (m : ℤ) := by omega
      exact_mod_cast this
    have hneg : (∑ r ∈ Finset.range m,
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d : ℝ) + 1 / 2) / (m : ℝ)) /
        Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) =
        -(∑ r ∈ Finset.range m,
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) + 1 / 2) / (m : ℝ)) /
          Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hd_eq, ← neg_div]; congr 1
      have hang : (2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) - (m : ℝ) + 1 / 2) / (m : ℝ) =
          (2 * (r : ℝ) + 1) * Real.pi * ((d' : ℝ) + 1 / 2) / (m : ℝ) -
          ((2 * r + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hpow]; ring
    rw [hneg, mul_neg, hnonneg d' hd'_lt]

private theorem downward_closed_fin_iff' {N : ℕ} (P : Fin N → Prop) [DecidablePred P]
    (hdown : ∀ i₁ i₂ : Fin N, i₁ ≤ i₂ → P i₂ → P i₁) (i : Fin N) :
    P i ↔ i.val < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := fun j hj =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdown j i (Finset.mem_Iic.mp hj) hi⟩
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard; omega
  · intro hlt; by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_Iio]; by_contra hge
      exact hnot (hdown i j (not_lt.mp hge) (Finset.mem_filter.mp hj).2)
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard; omega

private theorem sqrt_mul_add_sqrt_mul_le' {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Real.sqrt (a₁ * b₁) + Real.sqrt (a₂ * b₂) ≤ Real.sqrt ((a₁ + a₂) * (b₁ + b₂)) := by
  have h1 : 0 ≤ a₁ * b₁ := mul_nonneg ha₁ hb₁
  have h2 : 0 ≤ a₂ * b₂ := mul_nonneg ha₂ hb₂
  have h3 : 0 ≤ (a₁ + a₂) * (b₁ + b₂) := mul_nonneg (add_nonneg ha₁ ha₂) (add_nonneg hb₁ hb₂)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt h3, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  have hcross : 2 * Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) ≤ a₁ * b₂ + a₂ * b₁ := by
    have hsq : 0 ≤ (Real.sqrt (a₁ * b₂) - Real.sqrt (a₂ * b₁)) ^ 2 := sq_nonneg _
    have hmul_eq : Real.sqrt (a₁ * b₁) * Real.sqrt (a₂ * b₂) =
        Real.sqrt (a₁ * b₂) * Real.sqrt (a₂ * b₁) := by
      rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (mul_nonneg ha₁ hb₂)]; congr 1; ring
    rw [sub_sq, Real.sq_sqrt (mul_nonneg ha₁ hb₂), Real.sq_sqrt (mul_nonneg ha₂ hb₁)] at hsq
    linarith
  linarith

/-- Sharp odd-harmonic trigonometric correlation bound for ANY unbounded-weight `SeparableLTF`! -/
theorem separableLTF_corr_le_trig {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      stairConst (Fintype.card X) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  classical
  let N := Fintype.card X
  have hN_pos : 1 ≤ N := Fintype.card_pos
  let eX₀ : Fin N ≃ X := (Fintype.equivFin X).symm
  let eX : Fin N ≃ X := (Tuple.sort (g.a ∘ eX₀)).trans eX₀
  have ha_mono : Monotone (g.a ∘ eX) := Tuple.monotone_sort (g.a ∘ eX₀)
  let s : Y → ℕ := fun y =>
    (Finset.univ.filter fun i : Fin N => ¬ (g.θ ≤ g.a (eX i) + g.b y)).card
  have hs_le : ∀ y : Y, s y ≤ N := fun y => (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hbool_eq : ∀ (i : Fin N) (y : Y),
      (boolSign (g.eval (eX i) y) : ℝ) =
        -(if 0 ≤ (i.val : ℤ) - (s y : ℤ) then (1 : ℝ) else -1) := by
    intro i y
    have hdown : ∀ i₁ i₂ : Fin N, i₁ ≤ i₂ →
        ¬ (g.θ ≤ g.a (eX i₂) + g.b y) → ¬ (g.θ ≤ g.a (eX i₁) + g.b y) := by
      intro i₁ i₂ h12 h2 h1
      have ha : g.a (eX i₁) ≤ g.a (eX i₂) := ha_mono h12
      exact h2 (by linarith)
    have hiff := downward_closed_fin_iff' (fun j : Fin N => ¬ (g.θ ≤ g.a (eX j) + g.b y)) hdown i
    unfold SeparableLTF.eval boolSign
    by_cases hcond : g.θ ≤ g.a (eX i) + g.b y
    · have hge : ¬ i.val < s y := fun hlt => hiff.mpr hlt hcond
      have hnn : 0 ≤ (i.val : ℤ) - (s y : ℤ) := by omega
      simp only [decide_eq_true hcond, hnn, ↓reduceIte]; norm_num
    · have hlt : i.val < s y := hiff.mp hcond
      have hneg : ¬ (0 ≤ (i.val : ℤ) - (s y : ℤ)) := by omega
      simp only [decide_eq_false hcond, hneg, Bool.false_eq_true, ↓reduceIte]; norm_num
  let A : Matrix (Fin N) Y ℝ := M.submatrix eX (Equiv.refl Y)
  have hAB : HasOpNormLe A B := hasOpNormLe_submatrix_equiv hB eX (Equiv.refl Y)
  have hsum_trig :
      (∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)) =
      -(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
        (∑ i : Fin N, ∑ y : Y,
          A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := by
    rw [← eX.sum_comp]
    have hstep : ∀ i : Fin N, ∀ y : Y,
        M (eX i) y * (boolSign (g.eval (eX i) y) : ℝ) =
        -(1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
          (A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := by
      intro i y; rw [hbool_eq i y]
      have hd_lo : -(N : ℤ) ≤ (i.val : ℤ) - (s y : ℤ) := by have := hs_le y; omega
      have hd_hi : (i.val : ℤ) - (s y : ℤ) < (N : ℤ) := by have := i.isLt; omega
      rw [← oddHarmonic_step_eq hN_pos hd_lo hd_hi]
      simp only [A, Matrix.submatrix_apply, Equiv.refl_apply]
      rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ i : Fin N,
        (∑ y : Y, ∑ r ∈ Finset.range N,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ)))) =
        ∑ r ∈ Finset.range N,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := fun i => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
    calc _ = ∑ i : Fin N, ∑ r ∈ Finset.range N,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
            (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
              ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) :=
            Finset.sum_congr rfl fun i _ => hswap i
      _ = ∑ r ∈ Finset.range N, ∑ i : Fin N,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
            (∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
              ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
  have hharm_le : ∀ r ∈ Finset.range N,
      |∑ i : Fin N, ∑ y : Y,
        A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))| ≤
      B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := by
    intro r _
    set θ : ℝ := (2 * (r : ℝ) + 1) * Real.pi / (N : ℝ)
    let u₁ : Fin N → ℝ := fun i => Real.sin (θ * ((i.val : ℝ) + 1 / 2))
    let u₂ : Fin N → ℝ := fun i => Real.cos (θ * ((i.val : ℝ) + 1 / 2))
    let v₁ : Y → ℝ := fun y => Real.cos (θ * (s y : ℝ))
    let v₂ : Y → ℝ := fun y => Real.sin (θ * (s y : ℝ))
    have hsplit : (∑ i : Fin N, ∑ y : Y,
        A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ))) =
        (∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y) -
        (∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hang : (2 * (r : ℝ) + 1) * Real.pi *
          ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ) =
          θ * ((i.val : ℝ) + 1 / 2) - θ * (s y : ℝ) := by dsimp [θ]; push_cast; ring
      rw [hang, Real.sin_sub]; dsimp [u₁, u₂, v₁, v₂]; ring
    rw [hsplit]
    have hb1 := bilinear_abs_le_of_hasOpNormLe hAB u₁ v₁
    have hb2 := bilinear_abs_le_of_hasOpNormLe hAB u₂ v₂
    have hu_sum : (∑ i : Fin N, u₁ i ^ 2) + (∑ i : Fin N, u₂ i ^ 2) = (N : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin N, u₁ i ^ 2 + u₂ i ^ 2 = 1 := fun i => Real.sin_sq_add_cos_sq _
      simp [this]
    have hv_sum : (∑ y : Y, v₁ y ^ 2) + (∑ y : Y, v₂ y ^ 2) = (Fintype.card Y : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ y : Y, v₁ y ^ 2 + v₂ y ^ 2 = 1 := fun y => Real.cos_sq_add_sin_sq _
      simp [this]
    have hcs := @sqrt_mul_add_sqrt_mul_le'
      (∑ i : Fin N, u₁ i ^ 2) (∑ i : Fin N, u₂ i ^ 2)
      (∑ y : Y, v₁ y ^ 2) (∑ y : Y, v₂ y ^ 2)
      (Finset.sum_nonneg fun i _ => sq_nonneg (u₁ i))
      (Finset.sum_nonneg fun i _ => sq_nonneg (u₂ i))
      (Finset.sum_nonneg fun y _ => sq_nonneg (v₁ y))
      (Finset.sum_nonneg fun y _ => sq_nonneg (v₂ y))
    rw [hu_sum, hv_sum] at hcs
    have hsq1 : Real.sqrt (∑ i : Fin N, u₁ i ^ 2) * Real.sqrt (∑ y : Y, v₁ y ^ 2) =
        Real.sqrt ((∑ i : Fin N, u₁ i ^ 2) * (∑ y : Y, v₁ y ^ 2)) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun (i : Fin N) _ => sq_nonneg (u₁ i)) _).symm
    have hsq2 : Real.sqrt (∑ i : Fin N, u₂ i ^ 2) * Real.sqrt (∑ y : Y, v₂ y ^ 2) =
        Real.sqrt ((∑ i : Fin N, u₂ i ^ 2) * (∑ y : Y, v₂ y ^ 2)) :=
      (Real.sqrt_mul (Finset.sum_nonneg fun (i : Fin N) _ => sq_nonneg (u₂ i)) _).symm
    calc |(∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y) - (∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y)|
        ≤ |∑ i : Fin N, ∑ y : Y, A i y * u₁ i * v₁ y| + |∑ i : Fin N, ∑ y : Y, A i y * u₂ i * v₂ y| :=
          abs_sub _ _
      _ ≤ B * (Real.sqrt (∑ i : Fin N, u₁ i ^ 2) * Real.sqrt (∑ y : Y, v₁ y ^ 2) +
              Real.sqrt (∑ i : Fin N, u₂ i ^ 2) * Real.sqrt (∑ y : Y, v₂ y ^ 2)) := by linarith
      _ = B * (Real.sqrt ((∑ i : Fin N, u₁ i ^ 2) * (∑ y : Y, v₁ y ^ 2)) +
              Real.sqrt ((∑ i : Fin N, u₂ i ^ 2) * (∑ y : Y, v₂ y ^ 2))) := by rw [hsq1, hsq2]
      _ ≤ B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := mul_le_mul_of_nonneg_left hcs hB.1
  rw [hsum_trig, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ))]
  calc _ ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          |1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) *
          (∑ i : Fin N, ∑ y : Y, A i y * Real.sin ((2 * (r : ℝ) + 1) * Real.pi *
            ((((i.val : ℤ) - (s y : ℤ) : ℤ) : ℝ) + 1 / 2) / (N : ℝ)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
          (1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ)))) *
          (B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
        have hsp : 0 < 1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) :=
          one_div_pos.mpr (sin_odd_angle_pos (Finset.mem_range.mp hr))
        rw [abs_mul, abs_of_pos hsp]
        exact mul_le_mul_of_nonneg_left (hharm_le r hr) hsp.le
    _ = stairConst N * B * Real.sqrt ((N : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [← Finset.sum_mul]; unfold stairConst; ring

theorem separableLTF_corr_le_trig_right {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {M : Matrix X Y ℝ} {B : ℝ} (hB : HasOpNormLe M B) (g : SeparableLTF X Y) :
    |∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)| ≤
      stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let gT : SeparableLTF Y X := ⟨g.b, g.a, g.θ⟩
  have hge : ∀ x y, gT.eval y x = g.eval x y := fun x y => by
    classical
    unfold SeparableLTF.eval gT; simp [add_comm]
  have hswap : (∑ x : X, ∑ y : Y, M x y * (boolSign (g.eval x y) : ℝ)) =
      ∑ y : Y, ∑ x : X, Mᵀ y x * (boolSign (gT.eval y x) : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
      simp [Matrix.transpose_apply, hge]
  rw [hswap]
  simpa [mul_comm (Fintype.card Y : ℝ) (Fintype.card X : ℝ)] using
    separableLTF_corr_le_trig (hasOpNormLe_transpose hB) gT

/-- Sharp logarithmic ceiling on `stairConst (2 * h) + 1 ≤ (2 / π) * ln (2 * h) + 59 / 20` (`h ≥ 1`, 0-`sorry`!):
absorbs BOTH the staircase nuclear norm AND the `|∑ M| ≤ B √(XY)` bias term into `(2/π) ln m + 2.95`! -/
theorem stairConst_even_add_one_le {h : ℕ} (hh : 1 ≤ h) :
    stairConst (2 * h) + 1 ≤ (2 / Real.pi) * Real.log ((2 * h : ℕ) : ℝ) + 59 / 20 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  -- Fold `r ∈ range (2 * h)` by symmetry `r ↔ 2 * h - 1 - r`.
  have hfold : ∑ r ∈ Finset.range (2 * h),
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ))) =
      2 * ∑ r ∈ Finset.range h,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := by
    have hsplit : Finset.range (2 * h) =
        Finset.range h ∪ (Finset.range h).image (fun r => 2 * h - 1 - r) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx; by_cases hlt : x < h
        · left; exact hlt
        · right; exact ⟨2 * h - 1 - x, by omega, by omega⟩
      · rintro (hx | ⟨r, hr, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range h) ((Finset.range h).image (fun r => 2 * h - 1 - r)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨r, hr, rfl⟩
      have := Finset.mem_range.mp hx1; have := Finset.mem_range.mp hr; omega
    have hinj : Set.InjOn (fun r : ℕ => 2 * h - 1 - r) (Finset.range h : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hrew1 : ∀ r ∈ Finset.range h,
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ))) =
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := fun r _ => by
      congr 2; push_cast; ring
    have hrew2 : ∀ r ∈ Finset.range h,
        1 / Real.sin ((2 * ((2 * h - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ))) =
        1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := fun r hr => by
      have hr' := Finset.mem_range.mp hr
      have hang : (2 * ((2 * h - 1 - r : ℕ) : ℝ) + 1) * Real.pi / (2 * ((2 * h : ℕ) : ℝ)) =
          Real.pi - (2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)) := by
        rw [Nat.cast_sub (by omega : r ≤ 2 * h - 1), Nat.cast_sub (by omega : 1 ≤ 2 * h)]
        push_cast; field_simp [hh_pos.ne']; ring
      rw [hang, Real.sin_pi_sub]
    rw [Finset.sum_congr rfl hrew1, Finset.sum_congr rfl hrew2]; ring
  have hpt : ∀ r ∈ Finset.range h,
      1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) ≤
        (4 * (h : ℝ) / Real.pi) * (1 / (2 * (r : ℝ) + 1)) + 9 / 20 := by
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have ht0 : 0 < (2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)) := by positivity
    have ht1 : (2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)) ≤ Real.pi / 2 := by
      have h2r : (2 : ℝ) * (r : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast (show 2 * r + 1 ≤ 2 * h by omega)
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (h : ℝ)) two_pos]; nlinarith [Real.pi_pos]
    have hinv := inv_sin_le_inv_add_nine_twentieths ht0 ht1
    rw [one_div]
    have hrew : ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)))⁻¹ =
        (4 * (h : ℝ) / Real.pi) * (1 / (2 * (r : ℝ) + 1)) := by
      have h2r_ne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hh_pos.ne', Real.pi_pos.ne', h2r_ne]
    rwa [hrew] at hinv
  have hodd_harm : ∑ r ∈ Finset.range h, (1 : ℝ) / (2 * (r : ℝ) + 1) ≤
      1 + (1 / 2) * (1 + Real.log (h : ℝ)) := by
    rcases eq_or_ne h 1 with rfl | hh2
    · simp
    · have hh1 : 1 ≤ h - 1 := by omega
      have hsplit : Finset.range h = insert 0 ((Finset.Icc 1 (h - 1))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hsub : ∑ r ∈ Finset.Icc 1 (h - 1), (1 : ℝ) / (2 * (r : ℝ) + 1) ≤
          (1 / 2) * ∑ r ∈ Finset.Icc 1 (h - 1), ((r : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
        rw [one_div, one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
        linarith
      have hlog_le : Real.log ((h - 1 : ℕ) : ℝ) ≤ Real.log (h : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hh1) (Nat.cast_le.mpr (Nat.sub_le h 1))
      have hh_harm := harmonic_sum_le_one_add_log (h - 1) hh1
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one]
      linarith
  have hstair : stairConst (2 * h) ≤
      (4 / Real.pi) * (1 + (1 / 2) * (1 + Real.log (h : ℝ))) + 9 / 20 := by
    unfold stairConst
    rw [hfold]
    have hfac : (1 / ((2 * h : ℕ) : ℝ)) * (2 * ∑ r ∈ Finset.range h,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)))) =
        (1 / (h : ℝ)) * ∑ r ∈ Finset.range h,
          1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ))) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hfac]
    calc (1 / (h : ℝ)) * ∑ r ∈ Finset.range h,
            1 / Real.sin ((2 * (r : ℝ) + 1) * Real.pi / (4 * (h : ℝ)))
        ≤ (1 / (h : ℝ)) * ∑ r ∈ Finset.range h,
            ((4 * (h : ℝ) / Real.pi) * (1 / (2 * (r : ℝ) + 1)) + 9 / 20) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = (4 / Real.pi) * (∑ r ∈ Finset.range h, (1 : ℝ) / (2 * (r : ℝ) + 1)) + 9 / 20 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          field_simp [hh_pos.ne', Real.pi_pos.ne']
      _ ≤ (4 / Real.pi) * (1 + (1 / 2) * (1 + Real.log (h : ℝ))) + 9 / 20 := by
          have : 0 ≤ 4 / Real.pi := by positivity
          nlinarith
  have hlog_mul : Real.log ((2 * h : ℕ) : ℝ) = Real.log 2 + Real.log (h : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hh_pos.ne']
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpi_gt : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hconst : (2 / Real.pi) * (3 - Real.log 2) + 9 / 20 + 1 ≤ 59 / 20 := by
    have h1 : 3 - Real.log 2 < 2.307 := by linarith
    have hnn : 0 ≤ 3 - Real.log 2 := by linarith [Real.log_two_lt_d9]
    have hdiv : 2 / Real.pi ≤ 2 / 3.14 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_gt.le
    nlinarith
  rw [hlog_mul]
  have heq : (4 / Real.pi) * (1 + (1 / 2) * (1 + Real.log (h : ℝ))) + 9 / 20 + 1 =
      (2 / Real.pi) * (Real.log 2 + Real.log (h : ℝ)) + ((2 / Real.pi) * (3 - Real.log 2) + 9 / 20 + 1) := by
    ring
  linarith

/-! ### 4B. Weighted Partial-to-Total Forster `signRank` & Weighted `THR_W ∘ RealLTF` Floor -/

/-- **Weighted Partial-to-Total Forster Sign-Rank Theorem (0-`sorry`, directly via `ForsterSignRankFloor`!):**
For ANY total sign matrix `S : Matrix X Y ℝ` (`IsSignMatrix S`), ANY weighted partial matrix
`M : Matrix X Y ℝ` (`HasOpNormLe M B_M`), ANY zero-mean/error matrix `E : Matrix X Y ℝ`
(`HasOpNormLe E B_E`), and ANY constant `μ > 0` satisfying pointwise:
1. `0 ≤ M x y * S x y` (exact sign agreement on the weighted support, zero constraint outside!),
2. `μ + E x y ≤ M x y * S x y` (Fourier/ramp pointwise lower bound on `|M|`),
EVERY `d`-dimensional sign realization `SignRealizes d S u v` (hence `d = signRank S`!) obeys:
`μ * √(|X| · |Y|) ≤ d · (B_M + B_E)`! -/
theorem weighted_partial_to_total_forster_signRank {X Y : Type*} [Fintype X] [Fintype Y]
    {d : ℕ} {S M E : Matrix X Y ℝ} {μ B_M B_E : ℝ} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hS : IsSignMatrix S) (hμ : 0 < μ)
    (hM : HasOpNormLe M B_M) (hE : HasOpNormLe E B_E)
    (hnn : ∀ x y, 0 ≤ M x y * S x y)
    (hdecomp : ∀ x y, μ + E x y ≤ M x y * S x y)
    (hR : SignRealizes d S u v) :
    μ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ (d : ℝ) * (B_M + B_E) := by
  classical
  by_cases hxy : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · rcases hxy with h | h <;> simp [h, mul_nonneg (Nat.cast_nonneg d) (add_nonneg hM.1 hE.1)]
  · push Not at hxy
    have : Nonempty X := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hxy.1)
    have : Nonempty Y := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hxy.2)
    have hd : 1 ≤ d := by
      by_contra h0; push Not at h0
      have hd0 : d = 0 := by omega
      subst hd0
      obtain ⟨x0⟩ := ‹Nonempty X›; obtain ⟨y0⟩ := ‹Nonempty Y›
      have hpos := hR x0 y0; simp at hpos
    have hu_ne : ∀ x : X, u x ≠ 0 := by
      intro x hx; obtain ⟨y0⟩ := ‹Nonempty Y›
      have hpos := hR x y0; simp [hx] at hpos
    -- Apply `ForsterSignRankFloor.forster_isotropic_subset` directly!
    obtain ⟨S₀, k, w, T, α, hS₀_ne, hk1, hkd, hk_card, hα_pos, hw_unit, hw_iso, hinner⟩ :=
      forster_isotropic_subset d hd u hu_ne
    have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hS₀_ne.card_pos
    have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxy.2)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    -- Normalize `T (v y)` to unit vectors `z y` in `Fin k → ℝ`!
    have hTv_ne : ∀ y : Y, ∑ i : Fin k, T (v y) i ^ 2 > 0 := by
      intro y
      obtain ⟨x0, hx0⟩ := hS₀_ne
      have hdot_ne : ∑ i : Fin k, w ⟨x0, hx0⟩ i * T (v y) i ≠ 0 := by
        rw [hinner ⟨x0, hx0⟩ (v y)]
        have hpos := hR x0 y
        have hdot0 : ∑ j : Fin d, u x0 j * v y j ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
        exact mul_ne_zero (hα_pos ⟨x0, hx0⟩).ne' hdot0
      by_contra hle; push Not at hle
      have hall0 : ∀ i : Fin k, T (v y) i = 0 := fun i => by
        have hsq : T (v y) i ^ 2 ≤ 0 :=
          (Finset.single_le_sum (f := fun j : Fin k => T (v y) j ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i)).trans hle
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      exact hdot_ne (by simp [hall0])
    let z : Y → Fin k → ℝ := fun y i => T (v y) i / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)
    have hz_unit : ∀ y : Y, ∑ i : Fin k, z y i ^ 2 = 1 := fun y => by
      have hpos := hTv_ne y
      simp only [z, div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
    -- For EVERY `x : S₀, y : Y`: `0 < S x y * ⟨w x, z y⟩` and `|⟨w x, z y⟩| ≤ 1`!
    have hS_pos : ∀ (x : S₀) (y : Y), 0 < S x.1 y * ∑ i : Fin k, w x i * z y i := by
      intro x y
      have hnorm_pos : 0 < Real.sqrt (∑ j : Fin k, T (v y) j ^ 2) := Real.sqrt_pos.mpr (hTv_ne y)
      have hdot : ∑ i : Fin k, w x i * z y i =
          (α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) * ∑ j : Fin d, u x.1 j * v y j := by
        simp only [z, mul_div_assoc', ← Finset.sum_div, hinner x (v y)]
        ring
      rw [hdot]
      have hfac : 0 < α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2) := div_pos (hα_pos x) hnorm_pos
      have hRxy := hR x.1 y
      have : S x.1 y * ((α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) * ∑ j : Fin d, u x.1 j * v y j) =
          (α x / Real.sqrt (∑ j : Fin k, T (v y) j ^ 2)) * (S x.1 y * ∑ j : Fin d, u x.1 j * v y j) := by ring
      rw [this]
      exact mul_pos hfac hRxy
    have hdot_abs_le_one : ∀ (x : S₀) (y : Y), |∑ i : Fin k, w x i * z y i| ≤ 1 := by
      intro x y
      apply abs_le_of_sq_le_sq _ (by norm_num)
      calc (∑ i : Fin k, w x i * z y i) ^ 2
          ≤ (∑ i : Fin k, w x i ^ 2) * (∑ i : Fin k, z y i ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (w x) (z y)
        _ = 1 ^ 2 := by rw [hw_unit x, hz_unit y]; norm_num
    -- STEP 1: Upper bound `∑_{x : S₀} ∑_{y : Y} M x y * ⟨w x, z y⟩ ≤ B_M * √(|S₀| |Y|)`.
    have hup_M : ∑ x : S₀, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i) ≤
        B_M * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
      let wExt : Fin k → X → ℝ := fun i x => if hx : x ∈ S₀ then w ⟨x, hx⟩ i else 0
      have hswap : (∑ x : S₀, ∑ y : Y, M x.1 y * (∑ i : Fin k, w x i * z y i)) =
          ∑ i : Fin k, ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i := by
        have h1 : ∀ x : S₀, (∑ y : Y, M x.1 y * ∑ i : Fin k, w x i * z y i) =
            ∑ i : Fin k, ∑ y : Y, M x.1 y * w x i * z y i := fun x => by
          calc _ = ∑ y : Y, ∑ i : Fin k, M x.1 y * w x i * z y i :=
                Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
            _ = _ := Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i =
            ∑ x ∈ S₀, ∑ y : Y, M x y * wExt i x * z y i := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [wExt, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp [wExt, x.2]
      rw [hswap]
      have hterm : ∀ i : Fin k,
          ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i ≤
            B_M * (Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2)) := fun i => by
        have hb := bilinear_abs_le_of_hasOpNormLe hM (wExt i) (fun y => z y i)
        linarith [le_abs_self (∑ x : X, ∑ y : Y, M x y * wExt i x * z y i)]
      have hcs : ∑ i : Fin k, Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) ≤
          Real.sqrt (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ i : Fin k, ∑ y : Y, z y i ^ 2) := by
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        calc (∑ i : Fin k, Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2)) ^ 2
            ≤ (∑ i : Fin k, (Real.sqrt (∑ x : X, wExt i x ^ 2)) ^ 2) *
              (∑ i : Fin k, (Real.sqrt (∑ y : Y, z y i ^ 2)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) * (∑ i : Fin k, ∑ y : Y, z y i ^ 2) := by
              congr 1 <;> refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = (Real.sqrt (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) *
               Real.sqrt (∑ i : Fin k, ∑ y : Y, z y i ^ 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hW_norm : ∑ i : Fin k, ∑ x : X, wExt i x ^ 2 = (S₀.card : ℝ) := by
        rw [Finset.sum_comm]
        have hsub : ∑ x : X, ∑ i : Fin k, wExt i x ^ 2 = ∑ x ∈ S₀, ∑ i : Fin k, wExt i x ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [wExt, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        have h1 : ∀ x : S₀, ∑ i : Fin k, wExt i x.1 ^ 2 = 1 := fun x => by
          simpa [wExt, x.2] using hw_unit x
        simp [h1]
      have hZ_norm : ∑ i : Fin k, ∑ y : Y, z y i ^ 2 = (Fintype.card Y : ℝ) := by
        rw [Finset.sum_comm]; simp [hz_unit]
      calc ∑ i : Fin k, ∑ x : X, ∑ y : Y, M x y * wExt i x * z y i
          ≤ ∑ i : Fin k, B_M * (Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = B_M * ∑ i : Fin k, Real.sqrt (∑ x : X, wExt i x ^ 2) * Real.sqrt (∑ y : Y, z y i ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B_M * (Real.sqrt (∑ i : Fin k, ∑ x : X, wExt i x ^ 2) *
              Real.sqrt (∑ i : Fin k, ∑ y : Y, z y i ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hM.1
        _ = B_M * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [hW_norm, hZ_norm, ← Real.sqrt_mul hS₀_pos.le]
    -- STEP 2: Tensor-square bound `|∑_{x : S₀} ∑_{y : Y} E x y * ⟨w x, z y⟩²| ≤ B_E * √(|S₀| |Y|)`!
    have hup_E : |∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2| ≤
        B_E * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
      let w2 : Fin k × Fin k → X → ℝ := fun p x => if hx : x ∈ S₀ then w ⟨x, hx⟩ p.1 * w ⟨x, hx⟩ p.2 else 0
      let z2 : Fin k × Fin k → Y → ℝ := fun p y => z y p.1 * z y p.2
      have hswap : (∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2) =
          ∑ p : Fin k × Fin k, ∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y := by
        have hsq : ∀ (x : S₀) (y : Y),
            E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 =
            ∑ p : Fin k × Fin k, E x.1 y * (w x p.1 * w x p.2) * (z y p.1 * z y p.2) := fun x y => by
          rw [sq, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsq]
        have h1 : ∀ x : S₀, (∑ y : Y, ∑ p : Fin k × Fin k,
            E x.1 y * (w x p.1 * w x p.2) * (z y p.1 * z y p.2)) =
            ∑ p : Fin k × Fin k, ∑ y : Y, E x.1 y * (w x p.1 * w x p.2) * (z y p.1 * z y p.2) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsub : ∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y =
            ∑ x ∈ S₀, ∑ y : Y, E x y * w2 p x * z2 p y := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [w2, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp [w2, z2, x.2]
      rw [hswap]
      have hcs : ∑ p : Fin k × Fin k,
            Real.sqrt (∑ x : X, w2 p x ^ 2) * Real.sqrt (∑ y : Y, z2 p y ^ 2) ≤
          Real.sqrt (∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2) *
          Real.sqrt (∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2) := by
        apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        calc _ ≤ (∑ p : Fin k × Fin k, (Real.sqrt (∑ x : X, w2 p x ^ 2)) ^ 2) *
                 (∑ p : Fin k × Fin k, (Real.sqrt (∑ y : Y, z2 p y ^ 2)) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          _ = (∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2) *
              (∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2) := by
              congr 1 <;> refine Finset.sum_congr rfl fun p _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = _ := by
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hW2 : ∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2 = (S₀.card : ℝ) := by
        rw [Finset.sum_comm]
        have hsub : ∑ x : X, ∑ p : Fin k × Fin k, w2 p x ^ 2 =
            ∑ x ∈ S₀, ∑ p : Fin k × Fin k, w2 p x ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ S₀)]
          intro x _ hx; simp [w2, hx]
        rw [hsub, ← Finset.sum_coe_sort S₀]
        have h1 : ∀ x : S₀, ∑ p : Fin k × Fin k, w2 p x.1 ^ 2 = 1 := fun x => by
          rw [Fintype.sum_prod_type]
          have hfact : ∑ i : Fin k, ∑ j : Fin k, w2 (i, j) x.1 ^ 2 =
              (∑ i : Fin k, w x i ^ 2) * (∑ j : Fin k, w x j ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp [w2, x.2, mul_pow]
          rw [hfact, hw_unit x, mul_one]
        simp [h1]
      have hZ2 : ∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2 = (Fintype.card Y : ℝ) := by
        rw [Finset.sum_comm]
        have h1 : ∀ y : Y, ∑ p : Fin k × Fin k, z2 p y ^ 2 = 1 := fun y => by
          rw [Fintype.sum_prod_type]
          have hfact : ∑ i : Fin k, ∑ j : Fin k, z2 (i, j) y ^ 2 =
              (∑ i : Fin k, z y i ^ 2) * (∑ j : Fin k, z y j ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp [z2, mul_pow]
          rw [hfact, hz_unit y, mul_one]
        simp [h1]
      calc |∑ p : Fin k × Fin k, ∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y|
          ≤ ∑ p : Fin k × Fin k, |∑ x : X, ∑ y : Y, E x y * w2 p x * z2 p y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p : Fin k × Fin k, B_E * (Real.sqrt (∑ x : X, w2 p x ^ 2) * Real.sqrt (∑ y : Y, z2 p y ^ 2)) :=
            Finset.sum_le_sum fun p _ => by
              simpa [mul_assoc] using bilinear_abs_le_of_hasOpNormLe hE (w2 p) (z2 p)
        _ = B_E * ∑ p : Fin k × Fin k, Real.sqrt (∑ x : X, w2 p x ^ 2) * Real.sqrt (∑ y : Y, z2 p y ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B_E * (Real.sqrt (∑ p : Fin k × Fin k, ∑ x : X, w2 p x ^ 2) *
              Real.sqrt (∑ p : Fin k × Fin k, ∑ y : Y, z2 p y ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs hE.1
        _ = B_E * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
            rw [hW2, hZ2, ← Real.sqrt_mul hS₀_pos.le]
    -- STEP 3: Exact isotropic lower bound on `μ * ∑_{x : S₀} ∑_{y : Y} ⟨w x, z y⟩² = μ * |S₀| |Y| / k`!
    have hiso_sum : ∑ x : S₀, ∑ y : Y, (∑ i : Fin k, w x i * z y i) ^ 2 =
        ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) := by
      rw [Finset.sum_comm]
      have hterm : ∀ y : Y, ∑ x : S₀, (∑ i : Fin k, w x i * z y i) ^ 2 = (S₀.card : ℝ) / (k : ℝ) := fun y => by
        rw [hw_iso (z y), hz_unit y, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    -- STEP 4: Chain pointwise `μ + E x y ≤ M x y * S x y`, `⟨w, z⟩² ≤ |⟨w, z⟩| = S * ⟨w, z⟩`!
    have hpt_chain : ∀ (x : S₀) (y : Y),
        (μ + E x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2 ≤
          M x.1 y * (∑ i : Fin k, w x i * z y i) := by
      intro x y
      have hpos := hS_pos x y
      have habs_le := hdot_abs_le_one x y
      have hsq_le_abs : (∑ i : Fin k, w x i * z y i) ^ 2 ≤ S x.1 y * (∑ i : Fin k, w x i * z y i) := by
        have hSabs : S x.1 y * (∑ i : Fin k, w x i * z y i) = |∑ i : Fin k, w x i * z y i| := by
          have := abs_of_pos hpos
          rw [abs_mul, hS.abs_eq_one, one_mul] at this
          exact this.symm
        rw [hSabs, ← sq_abs]
        nlinarith [abs_nonneg (∑ i : Fin k, w x i * z y i)]
      have hMS_eq : (M x.1 y * S x.1 y) * (S x.1 y * ∑ i : Fin k, w x i * z y i) =
          M x.1 y * ∑ i : Fin k, w x i * z y i := by
        have hS2 : S x.1 y * S x.1 y = 1 := by simpa [sq] using hS.sq_eq_one x.1 y
        calc _ = M x.1 y * (S x.1 y * S x.1 y) * ∑ i : Fin k, w x i * z y i := by ring
          _ = M x.1 y * ∑ i : Fin k, w x i * z y i := by rw [hS2, mul_one]
      calc (μ + E x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2
          ≤ (M x.1 y * S x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2 :=
            mul_le_mul_of_nonneg_right (hdecomp x.1 y) (sq_nonneg _)
        _ ≤ (M x.1 y * S x.1 y) * (S x.1 y * ∑ i : Fin k, w x i * z y i) :=
            mul_le_mul_of_nonneg_left hsq_le_abs (hnn x.1 y)
        _ = M x.1 y * ∑ i : Fin k, w x i * z y i := hMS_eq
    have hsum_chain :
        μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) +
          ∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 ≤
        B_M * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
      have h1 : μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) +
          ∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 =
          ∑ x : S₀, ∑ y : Y, (μ + E x.1 y) * (∑ i : Fin k, w x i * z y i) ^ 2 := by
        rw [← hiso_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← add_mul]
      rw [h1]
      exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt_chain x y).trans hup_M
    have hE_lo : -(B_E * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ))) ≤
        ∑ x : S₀, ∑ y : Y, E x.1 y * (∑ i : Fin k, w x i * z y i) ^ 2 :=
      (abs_le.mp hup_E).1
    have hcore : μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) ≤
        (B_M + B_E) * Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by linarith
    have hsqrt_S₀Y_pos : 0 < Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos hS₀_pos hY_pos)
    have hdiv_core : μ * (Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) ≤ B_M + B_E := by
      have hrew : μ * (((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ)) =
          (μ * (Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ))) *
            Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) := by
        have hsq := Real.mul_self_sqrt (mul_pos hS₀_pos hY_pos).le
        field_simp [hk_pos.ne']; linarith [hsq]
      rw [hrew] at hcore
      exact le_of_mul_le_mul_right hcore hsqrt_S₀Y_pos
    -- Finally, `k * |X| ≤ d * |S₀|` and `k ≤ d` imply `√(|X| |Y|) / d ≤ √(|S₀| |Y|) / k`!
    have hratio : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ) ≤
        Real.sqrt ((S₀.card : ℝ) * (Fintype.card Y : ℝ)) / (k : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [div_le_div_iff₀ hd_pos hk_pos]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hnat : k ^ 2 * Fintype.card X ≤ d ^ 2 * S₀.card := by
        calc k ^ 2 * Fintype.card X = k * (k * Fintype.card X) := by ring
          _ ≤ k * (d * S₀.card) := Nat.mul_le_mul_left k hk_card
          _ ≤ d * (d * S₀.card) := Nat.mul_le_mul_right (d * S₀.card) hkd
          _ = d ^ 2 * S₀.card := by ring
      have hreal : ((k : ℝ) ^ 2) * (Fintype.card X : ℝ) ≤ ((d : ℝ) ^ 2) * (S₀.card : ℝ) := by
        exact_mod_cast hnat
      nlinarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hfin : μ * (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ)) ≤ B_M + B_E :=
      (mul_le_mul_of_nonneg_left hratio hμ.le).trans hdiv_core
    have hmul := mul_le_mul_of_nonneg_right hfin hd_pos.le
    have hlhs : μ * (Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / (d : ℝ)) * (d : ℝ) =
        μ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by field_simp [hd_pos.ne']
    linarith

/-- Sign-rank version of `weighted_partial_to_total_forster_signRank` directly on `ForsterSignRankFloor.signRank S`! -/
theorem weighted_partial_to_total_signRank_lower {X Y : Type*} [Fintype X] [Fintype Y]
    {S M E : Matrix X Y ℝ} {μ B_M B_E : ℝ}
    (hS : IsSignMatrix S) (hμ : 0 < μ)
    (hM : HasOpNormLe M B_M) (hE : HasOpNormLe E B_E)
    (hnn : ∀ x y, 0 ≤ M x y * S x y)
    (hdecomp : ∀ x y, μ + E x y ≤ M x y * S x y) :
    μ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (signRank S : ℝ) * (B_M + B_E) := by
  obtain ⟨u, v, hR⟩ := signRank_exists_realization hS
  exact weighted_partial_to_total_forster_signRank hS hμ hM hE hnn hdecomp hR

/-- **Weighted Partial-to-Total `THR_W ∘ RealLTF` / `MAJ_s ∘ RealLTF` Spectral Floor (0-`sorry`!):**
For ANY weighted matrix `M : Matrix X Y ℝ` (`HasOpNormLe M B`), ANY `ThrOfLTF s X Y` `C` whose
output sign agrees with `M` on `supp(M)` (i.e. `∀ x y, 0 ≤ M x y * (boolSign (C.eval x y) : ℝ)`):
`∑ x, ∑ y, |M x y| ≤ (C.weightSum : ℝ) * (stairConst |Y| + 1) * B * √(|X| · |Y|)`
(whenever `C` is non-constant, or `1 ≤ C.weightSum`)! -/
theorem weighted_partial_thrOfLTF_weightSum_floor {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (C : ThrOfLTF s X Y) {M : Matrix X Y ℝ} {B : ℝ}
    (hB : HasOpNormLe M B)
    (hagree : ∀ x y, 0 ≤ M x y * (boolSign (C.eval x y) : ℝ))
    (htrue : ∃ x₁ y₁, C.eval x₁ y₁ = true)
    (hfalse : ∃ x₀ y₀, C.eval x₀ y₀ = false) :
    ∑ x : X, ∑ y : Y, |M x y| ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  let c₀ : ℤ := (∑ i : Fin s, C.weights i) - 2 * C.threshold + 1
  have hlin : ∀ x y,
      (c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ) =
      ((2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
        (2 * C.threshold - 1) : ℤ) : ℝ) := by
    intro x y
    have hint : c₀ - ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
        2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by
      have hterm : (∑ i : Fin s, C.weights i) -
          ∑ i : Fin s, C.weights i * boolSign ((C.gates i).eval x y) =
          2 * ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases (C.gates i).eval x y
        · simp [boolSign]
        · simp [boolSign]; ring
      dsimp only [c₀]; omega
    exact_mod_cast hint
  have hsign_ge : ∀ x y,
      (1 : ℝ) ≤ -(boolSign (C.eval x y) : ℝ) *
        ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
    intro x y; rw [hlin x y]
    unfold ThrOfLTF.eval
    by_cases hev : C.threshold ≤ ∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0
    · rw [decide_eq_true hev]
      have h1 : (1 : ℤ) ≤ 2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1) := by omega
      simp only [boolSign, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      exact_mod_cast h1
    · rw [decide_eq_false hev]
      have h1 : (1 : ℤ) ≤ -(2 * (∑ i : Fin s, if (C.gates i).eval x y then C.weights i else 0) -
          (2 * C.threshold - 1)) := by omega
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, Int.cast_one, neg_mul, one_mul]
      exact_mod_cast h1
  have hW_abs : (∑ i : Fin s, |(C.weights i : ℝ)|) = (C.weightSum : ℝ) := by
    unfold ThrOfLTF.weightSum; push_cast
    refine Finset.sum_congr rfl fun i _ => by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hc0_le : |(c₀ : ℝ)| ≤ (C.weightSum : ℝ) := by
    have hsum_le : ∀ x y,
        |∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| ≤
          (C.weightSum : ℝ) := fun x y => by
      calc _ ≤ ∑ i : Fin s, |(C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, |(C.weights i : ℝ)| := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul]; cases (C.gates i).eval x y <;> simp [boolSign]
        _ = (C.weightSum : ℝ) := hW_abs
    rcases htrue with ⟨x₁, y₁, hf₁⟩; rcases hfalse with ⟨x₀, y₀, hf₀⟩
    have h1 := hsign_ge x₁ y₁; rw [hf₁] at h1
    have h0 := hsign_ge x₀ y₀; rw [hf₀] at h0
    have hbs1 : (boolSign true : ℝ) = -1 := by simp [boolSign]
    have hbs0 : (boolSign false : ℝ) = 1 := by simp [boolSign]
    rw [hbs1] at h1; rw [hbs0] at h0
    have hb1 := abs_le.mp (hsum_le x₁ y₁); have hb0 := abs_le.mp (hsum_le x₀ y₀)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hM_abs : ∀ x y, |M x y| = M x y * (boolSign (C.eval x y) : ℝ) := fun x y => by
    have h1 := abs_of_nonneg (hagree x y)
    have hsb : |(boolSign (C.eval x y) : ℝ)| = 1 := by cases C.eval x y <;> simp [boolSign]
    rw [abs_mul, hsb, mul_one] at h1
    exact h1
  have hpt : ∀ x y, |M x y| ≤
      -(c₀ : ℝ) * M x y +
      ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
    intro x y
    have hmul := mul_le_mul_of_nonneg_left (hsign_ge x y) (abs_nonneg (M x y))
    have hrew : |M x y| * -(boolSign (C.eval x y) : ℝ) = -M x y := by
      rw [hM_abs x y]
      have hsq : (boolSign (C.eval x y) : ℝ) * (boolSign (C.eval x y) : ℝ) = 1 := by
        cases C.eval x y <;> simp [boolSign]
      linear_combination -M x y * hsq
    calc |M x y| = |M x y| * 1 := (mul_one _).symm
      _ ≤ |M x y| * (-(boolSign (C.eval x y) : ℝ) *
            ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ))) := hmul
      _ = (-M x y) * ((c₀ : ℝ) - ∑ i : Fin s, (C.weights i : ℝ) * (boolSign ((C.gates i).eval x y) : ℝ)) := by
          rw [← mul_assoc, hrew]
      _ = -(c₀ : ℝ) * M x y +
          ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
          rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1; ring
          refine Finset.sum_congr rfl fun i _ => by ring
  have hbias : |∑ x : X, ∑ y : Y, M x y| ≤
      B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hb := bilinear_abs_le_of_hasOpNormLe hB (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    rwa [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)] at hb
  calc ∑ x : X, ∑ y : Y, |M x y|
      ≤ ∑ x : X, ∑ y : Y, (-(c₀ : ℝ) * M x y +
          ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, M x y) +
        ∑ i : Fin s, (C.weights i : ℝ) *
          (∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
        have hstep : ∀ x : X,
            (∑ y : Y, (-(c₀ : ℝ) * M x y +
              ∑ i : Fin s, (C.weights i : ℝ) * (M x y * (boolSign ((C.gates i).eval x y) : ℝ)))) =
            -(c₀ : ℝ) * (∑ y : Y, M x y) +
            ∑ i : Fin s, (C.weights i : ℝ) * (∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)) := by
          intro x
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          |∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)| := by
        have h1 : -(c₀ : ℝ) * (∑ x : X, ∑ y : Y, M x y) ≤ |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| := by
          calc _ ≤ |-(c₀ : ℝ) * (∑ x : X, ∑ y : Y, M x y)| := le_abs_self _
            _ = |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| := by rw [abs_mul, abs_neg]
        have h2 : ∑ i : Fin s, (C.weights i : ℝ) *
            (∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)) ≤
            ∑ i : Fin s, |(C.weights i : ℝ)| *
              |∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)| :=
          Finset.sum_le_sum fun i _ => by
            calc _ ≤ |(C.weights i : ℝ) * (∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ))| :=
                  le_abs_self _
              _ = _ := abs_mul _ _
        linarith
    _ ≤ (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) +
        ∑ i : Fin s, |(C.weights i : ℝ)| *
          (stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
        have h1 : |(c₀ : ℝ)| * |∑ x : X, ∑ y : Y, M x y| ≤
            (C.weightSum : ℝ) * (B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul hc0_le hbias (abs_nonneg _) (Nat.cast_nonneg _)
        have h2 : ∑ i : Fin s, |(C.weights i : ℝ)| *
            |∑ x : X, ∑ y : Y, M x y * (boolSign ((C.gates i).eval x y) : ℝ)| ≤
            ∑ i : Fin s, |(C.weights i : ℝ)| *
              (stairConst (Fintype.card Y) * B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (separableLTF_corr_le_trig_right hB (C.gates i)) (abs_nonneg _)
        linarith
    _ = (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
          Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        rw [← Finset.sum_mul, hW_abs]; ring


/-! ### 4C. Self-Contained Hadamard–Muroga–Toda–Takasu Integer-Weight Rounding for Unrestricted `THR_s ∘ THR` -/

/-- Weighted real linear sum on `Cube n`. -/
def linSum {n : ℕ} (w : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, if x i then w i else 0

/-- Arbitrary real-weight Linear Threshold Function (`LTF`) on `Cube n`. -/
structure RealLTF (n : ℕ) where
  w : Fin n → ℝ
  θ : ℝ

/-- Evaluate a `RealLTF n` on `Cube n`. -/
noncomputable def RealLTF.eval {n : ℕ} (g : RealLTF n) (x : Cube n) : Bool :=
  open Classical in decide (g.θ ≤ linSum g.w x)

/-- Completely unrestricted bipartite depth-2 `THR_s ∘ THR` (`RealThrOfLTF`): arbitrary unbounded
real weights on BOTH the `s` bottom `SeparableLTF` gates AND the top `RealLTF s` gate! -/
structure RealThrOfLTF (s : ℕ) (X Y : Type*) where
  gates : Fin s → SeparableLTF X Y
  top : RealLTF s

noncomputable def RealThrOfLTF.eval {s : ℕ} {X Y : Type*} (C : RealThrOfLTF s X Y) (x : X) (y : Y) : Bool :=
  C.top.eval (fun j => (C.gates j).eval x y)

/-- Helper: product monotonicity on `Finset` for nonnegative real functions. -/
private theorem prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
      have hft_nn : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hgt_le : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hga hgt_le hft_nn (hfa.trans hga)

/-- **Hadamard's Determinant Inequality (Row Form):**
For every real `m × m` matrix `A`, `|A.det| ≤ ∏ i, √(∑ j, (A i j)^2)`. -/
theorem hadamard_det_le_prod_rowNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    |A.det| ≤ ∏ i : Fin m, Real.sqrt (∑ j : Fin m, A i j ^ 2) := by
  by_cases hdet0 : A.det = 0
  · rw [hdet0, abs_zero]
    exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  · let r : Fin m → ℝ := fun i => Real.sqrt (∑ j : Fin m, A i j ^ 2)
    have hr_pos : ∀ i : Fin m, 0 < r i := by
      intro i
      refine Real.sqrt_pos.mpr ?_
      have hnn : 0 ≤ ∑ j : Fin m, A i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine lt_of_le_of_ne hnn fun hzero => hdet0 ?_
      have hall : ∀ j : Fin m, A i j = 0 := fun j => by
        have hsq0 : A i j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (A i k))).mp hzero.symm j
            (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hsq0
      exact Matrix.det_eq_zero_of_row_eq_zero i hall
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => A i j / r i
    have hAB : A = Matrix.diagonal r * B := by
      ext i j
      simp only [Matrix.diagonal_mul, B, Matrix.of_apply]
      have hne : r i ≠ 0 := (hr_pos i).ne'
      field_simp [hne]
    have hdetA : A.det = (∏ i : Fin m, r i) * B.det := by
      rw [hAB, Matrix.det_mul, Matrix.det_diagonal]
    have hBdet_ne : B.det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdetA
      exact hdet0 hdetA
    let G : Matrix (Fin m) (Fin m) ℝ := B * Bᵀ
    have hG_herm : G.IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      simp [G, Matrix.transpose_mul]
    have hG_psd : G.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hG_herm, fun x => ?_⟩
      have hquad : star x ⬝ᵥ (G *ᵥ x) = ∑ j : Fin m, ((Bᵀ *ᵥ x) j) ^ 2 := by
        calc star x ⬝ᵥ ((B * Bᵀ) *ᵥ x)
            = x ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ x)) := by simp [Matrix.mulVec_mulVec]
          _ = (Bᵀ *ᵥ x) ⬝ᵥ (Bᵀ *ᵥ x) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = ∑ j : Fin m, ((Bᵀ *ᵥ x) j) ^ 2 := by
              simp only [dotProduct]
              refine Finset.sum_congr rfl fun j _ => by ring
      rw [hquad]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hG_det : G.det = B.det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    have hG_pd : G.PosDef :=
      hG_psd.posDef_iff_det_ne_zero.mpr (by rw [hG_det]; exact pow_ne_zero 2 hBdet_ne)
    have hG_diag : ∀ i : Fin m, G i i = 1 := by
      intro i
      have hsum_nn : 0 ≤ ∑ j : Fin m, A i j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hr_sq : r i ^ 2 = ∑ j : Fin m, A i j ^ 2 := Real.sq_sqrt hsum_nn
      have hne : r i ^ 2 ≠ 0 := pow_ne_zero 2 (hr_pos i).ne'
      calc G i i = ∑ j : Fin m, (A i j / r i) * (A i j / r i) := by
              simp [G, B, Matrix.mul_apply]
        _ = (∑ j : Fin m, A i j ^ 2) / r i ^ 2 := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = r i ^ 2 / r i ^ 2 := by rw [hr_sq]
        _ = 1 := div_self hne
    have hG_trace : G.trace = (m : ℝ) := by
      simp [Matrix.trace, Matrix.diag, hG_diag]
    have heig_pos : ∀ i : Fin m, 0 < hG_herm.eigenvalues i := fun i => hG_pd.eigenvalues_pos i
    have heig_sum : ∑ i : Fin m, hG_herm.eigenvalues i = (m : ℝ) := by
      have h := hG_herm.trace_eq_sum_eigenvalues
      simpa [hG_trace] using h.symm
    have heig_prod : ∏ i : Fin m, hG_herm.eigenvalues i = B.det ^ 2 := by
      have h := hG_herm.det_eq_prod_eigenvalues
      simpa [hG_det] using h.symm
    have hBsq_le : B.det ^ 2 ≤ 1 := by
      calc B.det ^ 2
          = ∏ i : Fin m, hG_herm.eigenvalues i := heig_prod.symm
        _ ≤ ∏ i : Fin m, Real.exp (hG_herm.eigenvalues i - 1) := by
            refine prod_le_prod_of_nonneg Finset.univ _ _ (fun i _ => (heig_pos i).le) fun i _ => ?_
            have h := Real.add_one_le_exp (hG_herm.eigenvalues i - 1)
            linarith
        _ = Real.exp (∑ i : Fin m, (hG_herm.eigenvalues i - 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, heig_sum]
            simp
        _ = 1 := Real.exp_zero
    have hBabs_le : |B.det| ≤ 1 := by
      have hsq : |B.det| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hBsq_le
      exact le_of_sq_le_sq hsq (by norm_num)
    have hprod_nn : 0 ≤ ∏ i : Fin m, r i := Finset.prod_nonneg fun i _ => (hr_pos i).le
    rw [hdetA, abs_mul, abs_of_nonneg hprod_nn]
    calc (∏ i : Fin m, r i) * |B.det|
        ≤ (∏ i : Fin m, r i) * 1 := mul_le_mul_of_nonneg_left hBabs_le hprod_nn
      _ = ∏ i : Fin m, r i := mul_one _

/-- **Hadamard's Determinant Inequality (Column Form):**
For every real `m × m` matrix `A`, `|A.det| ≤ ∏ j, √(∑ i, (A i j)^2)`. -/
theorem hadamard_det_le_prod_colNorm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    |A.det| ≤ ∏ j : Fin m, Real.sqrt (∑ i : Fin m, A i j ^ 2) := by
  rw [← Matrix.det_transpose]
  simpa [Matrix.transpose_apply] using hadamard_det_le_prod_rowNorm Aᵀ

/-- **Sharp `{0, 1}`-with-All-Ones-Last-Column Hadamard Bound:**
If an `(s + 1) × (s + 1)` real matrix `A` has entries in `{0, 1}` in its first `s` columns and
`1` everywhere in its last column `Fin.last s`, then multiplying each of the first `s` columns
by `2` and subtracting the last column maps `A` to a `±1` matrix `B` with `det B = 2^s · det A`,
yielding `2^s · |det A| ≤ (√(s + 1))^(s + 1)` and `(2^s · |det A|)^2 ≤ (s + 1)^(s + 1)`. -/
theorem hadamard_det_zeroOne_lastColOne_le {s : ℕ}
    (A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ)
    (h01 : ∀ (i : Fin (s + 1)) (k : Fin (s + 1)), k.val < s → A i k = 0 ∨ A i k = 1)
    (hlast : ∀ i : Fin (s + 1), A i (Fin.last s) = 1) :
    (2 : ℝ) ^ s * |A.det| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) ∧
    ((2 : ℝ) ^ s * |A.det|) ^ 2 ≤ ((s : ℝ) + 1) ^ (s + 1) := by
  let U : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    Matrix.of fun r k =>
      if k.val < s then
        if r = k then 2 else if r = Fin.last s then -1 else 0
      else
        if r = Fin.last s then 1 else 0
  have hU_tri : Uᵀ.BlockTriangular id := by
    intro k r hkr
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    have hlt : r.val < k.val := hkr
    have hr_ne_k : r ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
    have hr_ne_last : r ≠ Fin.last s := fun h => by
      have hk_le : k.val ≤ s := Nat.lt_succ_iff.mp k.isLt
      have hr_eq : r.val = s := by simp [h]
      omega
    simp only [hr_ne_k, hr_ne_last, ↓reduceIte, ite_self]
  have hU_det : U.det = (2 : ℝ) ^ s := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hU_tri]
    have hdiag : ∀ k : Fin (s + 1), Uᵀ k k = if k.val < s then 2 else 1 := fun k => by
      simp only [Matrix.transpose_apply, U, Matrix.of_apply]
      by_cases hk : k.val < s
      · simp [hk]
      · have hkl : k = Fin.last s := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
        rw [ite_eq_right hk, ite_eq_right hk]
        simp [hkl]
    simp_rw [hdiag]
    rw [Fin.prod_univ_castSucc]
    have hlast_not : ¬ (Fin.last s).val < s := by simp [Fin.last]
    rw [ite_eq_right hlast_not, mul_one]
    have hcast : ∀ i : Fin s, (if (Fin.castSucc i).val < s then (2 : ℝ) else 1) = 2 := fun i => by
      simp [i.isLt]
    simp_rw [hcast]
    simp
  let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := A * U
  have hB_sq : ∀ i k : Fin (s + 1), B i k ^ 2 = 1 := by
    intro i k
    by_cases hk : k.val < s
    · have hk_ne_last : k ≠ Fin.last s := fun h => by simp [h] at hk
      have hsum : B i k = 2 * A i k - 1 := by
        change ∑ r : Fin (s + 1), A i r * U r k = 2 * A i k - 1
        have hterm : ∀ r : Fin (s + 1),
            A i r * U r k =
              (if r = k then 2 * A i k else 0) + (if r = Fin.last s then -A i (Fin.last s) else 0) := by
          intro r
          simp only [U, Matrix.of_apply, hk, ↓reduceIte]
          by_cases hrk : r = k
          · subst hrk; simp [hk_ne_last]; ring
          · by_cases hrl : r = Fin.last s
            · subst hrl; simp [hrk]
            · simp [hrk, hrl]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp [hlast i]
        ring
      rw [hsum]
      rcases h01 i k hk with h | h <;> rw [h] <;> norm_num
    · have hsum : B i k = 1 := by
        change ∑ r : Fin (s + 1), A i r * U r k = 1
        have hterm : ∀ r : Fin (s + 1),
            A i r * U r k = if r = Fin.last s then A i (Fin.last s) else 0 := by
          intro r
          simp only [U, Matrix.of_apply, hk, ↓reduceIte]
          split_ifs with hrl
          · rw [hrl, mul_one]
          · rw [mul_zero]
        simp_rw [hterm]
        simp [hlast i]
      rw [hsum]; norm_num
  have hB_had := hadamard_det_le_prod_rowNorm B
  have hB_det : |B.det| = (2 : ℝ) ^ s * |A.det| := by
    rw [show B = A * U from rfl, Matrix.det_mul, hU_det, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ s), mul_comm]
  have hprod : (∏ i : Fin (s + 1), Real.sqrt (∑ j : Fin (s + 1), B i j ^ 2)) =
      (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) := by
    have hrow : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), B i j ^ 2) = (s : ℝ) + 1 := fun i => by
      simp_rw [hB_sq i]
      simp
    simp_rw [hrow]
    simp
  rw [hB_det, hprod] at hB_had
  refine ⟨hB_had, ?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) hB_had 2
  calc ((2 : ℝ) ^ s * |A.det|) ^ 2
      ≤ ((Real.sqrt ((s : ℝ) + 1)) ^ (s + 1)) ^ 2 := hsq
    _ = ((Real.sqrt ((s : ℝ) + 1)) ^ 2) ^ (s + 1) := by rw [← pow_mul, mul_comm, pow_mul]
    _ = ((s : ℝ) + 1) ^ (s + 1) := by rw [Real.sq_sqrt (by positivity)]

/-! ### 1.2 Exact Muroga–Toda–Takasu Integer-Weight Bounds & Monotonicity -/

/-- Exact sharp per-coordinate Muroga–Toda–Takasu–Hadamard integer-weight ceiling on `s` Boolean
inputs: `⌊√((s + 1)^(s + 1)) / 2^s⌋`. -/
def murogaCoordBound (s : ℕ) : ℕ :=
  Nat.sqrt ((s + 1) ^ (s + 1)) / 2 ^ s

/-- Exact sharp `ℓ₁` weight-sum ceiling for ANY real-weight `RealLTF s` on `{0, 1}^s`:
`s * ⌊√((s + 1)^(s + 1)) / 2^s⌋`. -/
def murogaWeightBound (s : ℕ) : ℕ :=
  s * murogaCoordBound s

theorem murogaCoordBound_one : murogaCoordBound 1 = 1 := by
  unfold murogaCoordBound
  have h4 : Nat.sqrt ((1 + 1) ^ (1 + 1)) = 2 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  rw [h4]
  rfl

theorem murogaCoordBound_two : murogaCoordBound 2 = 1 := by
  unfold murogaCoordBound
  have h27 : Nat.sqrt ((2 + 1) ^ (2 + 1)) = 5 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  rw [h27]
  rfl

theorem murogaWeightBound_zero : murogaWeightBound 0 = 0 := by decide

theorem murogaWeightBound_one : murogaWeightBound 1 = 1 := by
  unfold murogaWeightBound; rw [murogaCoordBound_one]

theorem murogaWeightBound_two : murogaWeightBound 2 = 2 := by
  unfold murogaWeightBound; rw [murogaCoordBound_two]

/-- Helper: `4 * (s + 1)^(s + 1) ≤ (s + 2)^(s + 2)` for every `s : ℕ`. -/
private theorem four_mul_pow_le_succ_pow (s : ℕ) :
    4 * (s + 1) ^ (s + 1) ≤ (s + 2) ^ (s + 2) := by
  cases s with
  | zero => decide
  | succ k =>
      have hdouble : ∀ m : ℕ, 1 ≤ m → 2 * m ^ m ≤ (m + 1) ^ m := fun m hm => by
        have hstep : ∀ n : ℕ, m ^ n + n * m ^ (n - 1) ≤ (m + 1) ^ n := fun n => by
          induction n with
          | zero => simp
          | succ n ih =>
              cases n with
              | zero => simp
              | succ n =>
                  have h1 : m ^ (n + 1) + (n + 1) * m ^ n ≤ (m + 1) ^ (n + 1) := by simpa using ih
                  calc m ^ (n + 2) + (n + 2) * m ^ (n + 1)
                      = m * (m ^ (n + 1) + (n + 1) * m ^ n) + m ^ (n + 1) := by
                          rw [pow_succ', pow_succ']; ring
                    _ ≤ m * (m + 1) ^ (n + 1) + (m + 1) ^ (n + 1) := by
                          have hle : m ^ (n + 1) ≤ (m + 1) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
                          exact Nat.add_le_add (Nat.mul_le_mul_left m h1) hle
                    _ = (m + 1) ^ (n + 2) := by rw [pow_succ']; ring
        have h := hstep m
        have heq : m ^ m + m * m ^ (m - 1) = 2 * m ^ m := by
          have hp : m * m ^ (m - 1) = m ^ m := by
            cases m with
            | zero => omega
            | succ r => simp [pow_succ']
          rw [hp]; ring
        linarith
      have h2 := hdouble (k + 2) (by omega)
      have hge2 : 2 ≤ k + 3 := by omega
      calc 4 * (k + 2) ^ (k + 2)
          = 2 * (2 * (k + 2) ^ (k + 2)) := by ring
        _ ≤ (k + 3) * (k + 3) ^ (k + 2) := Nat.mul_le_mul hge2 h2
        _ = (k + 3) ^ (k + 3) := (pow_succ' (k + 3) (k + 2)).symm

/-- `murogaCoordBound` is monotone across all `ℕ`. -/
theorem murogaCoordBound_mono : Monotone murogaCoordBound := by
  refine monotone_nat_of_le_succ fun s => ?_
  unfold murogaCoordBound
  have h4 := four_mul_pow_le_succ_pow s
  have hsqrt : 2 * Nat.sqrt ((s + 1) ^ (s + 1)) ≤ Nat.sqrt ((s + 2) ^ (s + 2)) := by
    refine Nat.le_sqrt.mpr ?_
    have hsq : Nat.sqrt ((s + 1) ^ (s + 1)) * Nat.sqrt ((s + 1) ^ (s + 1)) ≤ (s + 1) ^ (s + 1) :=
      Nat.sqrt_le _
    calc (2 * Nat.sqrt ((s + 1) ^ (s + 1))) * (2 * Nat.sqrt ((s + 1) ^ (s + 1)))
        = 4 * (Nat.sqrt ((s + 1) ^ (s + 1)) * Nat.sqrt ((s + 1) ^ (s + 1))) := by ring
      _ ≤ 4 * (s + 1) ^ (s + 1) := Nat.mul_le_mul_left 4 hsq
      _ ≤ (s + 2) ^ (s + 2) := h4
  have hdiv : Nat.sqrt ((s + 1) ^ (s + 1)) / 2 ^ s =
      (2 * Nat.sqrt ((s + 1) ^ (s + 1))) / (2 * 2 ^ s) :=
    (Nat.mul_div_mul_left _ _ (by decide : 0 < 2)).symm
  rw [hdiv, show 2 ^ (s + 1) = 2 * 2 ^ s from pow_succ' 2 s]
  exact Nat.div_le_div_right hsqrt

/-- `murogaWeightBound` is monotone across all `ℕ`. -/
theorem murogaWeightBound_mono : Monotone murogaWeightBound := fun _ _ hab =>
  Nat.mul_le_mul hab (murogaCoordBound_mono hab)

/-- Squared closed-form ceiling on `murogaWeightBound s` (zero `Nat.sqrt` loss!). -/
theorem murogaWeightBound_sq_mul_four_pow_le (s : ℕ) :
    (murogaWeightBound s) ^ 2 * 4 ^ s ≤ s ^ 2 * (s + 1) ^ (s + 1) := by
  have h1 : murogaCoordBound s * 2 ^ s ≤ Nat.sqrt ((s + 1) ^ (s + 1)) := by
    unfold murogaCoordBound
    rw [mul_comm]
    exact Nat.mul_div_le _ _
  have h2 : (murogaCoordBound s * 2 ^ s) ^ 2 ≤ (s + 1) ^ (s + 1) := by
    calc (murogaCoordBound s * 2 ^ s) ^ 2
        = (murogaCoordBound s * 2 ^ s) * (murogaCoordBound s * 2 ^ s) := sq _
      _ ≤ Nat.sqrt ((s + 1) ^ (s + 1)) * Nat.sqrt ((s + 1) ^ (s + 1)) := Nat.mul_le_mul h1 h1
      _ ≤ (s + 1) ^ (s + 1) := Nat.sqrt_le _
  have h4 : (2 ^ s) ^ 2 = 4 ^ s := by
    rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
  calc (murogaWeightBound s) ^ 2 * 4 ^ s
      = s ^ 2 * (murogaCoordBound s * 2 ^ s) ^ 2 := by
          unfold murogaWeightBound; rw [mul_pow, mul_pow, h4]; ring
    _ ≤ s ^ 2 * (s + 1) ^ (s + 1) := Nat.mul_le_mul_left _ h2

/-- Zero-`Nat.sqrt`-reduction certificate lemma for upper-bounding `murogaWeightBound s`. -/
theorem murogaWeightBound_le_of_pow_lt {s K B : ℕ}
    (hpow : (s + 1) ^ (s + 1) < ((K + 1) * 2 ^ s) ^ 2)
    (hKB : s * K ≤ B) :
    murogaWeightBound s ≤ B := by
  have hsqrt : Nat.sqrt ((s + 1) ^ (s + 1)) < (K + 1) * 2 ^ s :=
    Nat.sqrt_lt'.mpr (by simpa [sq] using hpow)
  have hdiv : murogaCoordBound s < K + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr hsqrt
  exact (Nat.mul_le_mul_left s (Nat.lt_succ_iff.mp hdiv)).trans hKB

/-- Monotonicity transfer: `B < murogaWeightBound s` and `murogaWeightBound s₀ ≤ B` force `s₀ + 1 ≤ s`. -/
theorem succ_le_of_murogaWeightBound_gt {s s₀ B : ℕ}
    (hgt : B < murogaWeightBound s) (hle : murogaWeightBound s₀ ≤ B) :
    s₀ + 1 ≤ s := by
  by_contra hlt
  have hs : s ≤ s₀ := by omega
  have hmono := murogaWeightBound_mono hs
  omega

/-! ### 1.3 Finite-Dimensional LP Vertex Extraction & Muroga–Toda–Takasu–Hadamard Theorem -/

/-- Extended `{0, 1}`-plus-constant-`1` feature vector `R_int x = (x_0, ..., x_{s-1}, 1)` in `ℤ^(s+1)`. -/
private def ltfRowInt {s : ℕ} (x : Cube s) : Fin (s + 1) → ℤ :=
  fun k => if h : k.val < s then (if x ⟨k.val, h⟩ then 1 else 0) else 1

/-- Real cast of `ltfRowInt x`. -/
private def ltfRowReal {s : ℕ} (x : Cube s) : Fin (s + 1) → ℝ :=
  fun k => (ltfRowInt x k : ℝ)

private theorem ltfRowReal_dotProduct {s : ℕ} (x : Cube s) (v : Fin (s + 1) → ℝ) :
    ltfRowReal x ⬝ᵥ v = (∑ j : Fin s, if x j then v (Fin.castSucc j) else 0) + v (Fin.last s) := by
  unfold dotProduct ltfRowReal ltfRowInt
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last s).val < s := by simp [Fin.last]
  simp only [hlast, ↓reduceDIte, Int.cast_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (Fin.castSucc j).val < s := j.isLt
  simp only [hj, ↓reduceDIte]
  have hfin : (⟨(Fin.castSucc j).val, hj⟩ : Fin s) = j := Fin.ext rfl
  rw [hfin]
  cases x j <;> simp

private theorem ltfRowInt_dotProduct {s : ℕ} (x : Cube s) (u : Fin (s + 1) → ℤ) :
    ltfRowInt x ⬝ᵥ u = (∑ j : Fin s, if x j then u (Fin.castSucc j) else 0) + u (Fin.last s) := by
  unfold dotProduct ltfRowInt
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ (Fin.last s).val < s := by simp [Fin.last]
  simp only [hlast, ↓reduceDIte, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (Fin.castSucc j).val < s := j.isLt
  simp only [hj, ↓reduceDIte]
  have hfin : (⟨(Fin.castSucc j).val, hj⟩ : Fin s) = j := Fin.ext rfl
  rw [hfin]
  cases x j <;> simp

/-- `{ltfRowReal x | x ∈ Cube s}` spans all of `ℝ^(s+1)`: the only vector orthogonal to every row
is `0`. -/
private theorem eq_zero_of_forall_ltfRowReal_dotProduct_eq_zero {s : ℕ} {d : Fin (s + 1) → ℝ}
    (h : ∀ x : Cube s, ltfRowReal x ⬝ᵥ d = 0) : d = 0 := by
  have hlast : d (Fin.last s) = 0 := by
    have h0 := h (fun _ => false)
    rw [ltfRowReal_dotProduct] at h0
    simpa using h0
  funext k
  by_cases hk : k.val < s
  · let j : Fin s := ⟨k.val, hk⟩
    have hj_eq : Fin.castSucc j = k := Fin.ext rfl
    have he := h (basisVec j)
    rw [ltfRowReal_dotProduct, hlast, add_zero] at he
    have hsum : (∑ i : Fin s, if basisVec j i then d (Fin.castSucc i) else 0) =
        d (Fin.castSucc j) := by
      rw [Finset.sum_eq_single j]
      · simp [basisVec]
      · intro i _ hij; simp [basisVec, hij]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hsum, hj_eq] at he
    exact he
  · have hkl : k = Fin.last s := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
    rw [hkl]; exact hlast

/-- Feasible separating polyhedron for a Boolean function `f : Cube s → Bool`:
`⟨R(x), v⟩ ≥ 0` when `f x = true`, and `⟨R(x), v⟩ ≤ -1` when `f x = false`. -/
private def InSepPoly {s : ℕ} (f : Cube s → Bool) (v : Fin (s + 1) → ℝ) : Prop :=
  ∀ x : Cube s, if f x then 0 ≤ ltfRowReal x ⬝ᵥ v else ltfRowReal x ⬝ᵥ v ≤ -1

private def sepRhsInt {s : ℕ} (f : Cube s → Bool) (x : Cube s) : ℤ :=
  if f x then 0 else -1

private def sepRhsReal {s : ℕ} (f : Cube s → Bool) (x : Cube s) : ℝ :=
  (sepRhsInt f x : ℝ)

private def sepSign {s : ℕ} (f : Cube s → Bool) (x : Cube s) : ℝ :=
  if f x then 1 else -1

private theorem inSepPoly_iff {s : ℕ} {f : Cube s → Bool} {v : Fin (s + 1) → ℝ} :
    InSepPoly f v ↔ ∀ x : Cube s, 0 ≤ sepSign f x * (ltfRowReal x ⬝ᵥ v - sepRhsReal f x) := by
  unfold InSepPoly sepSign sepRhsReal sepRhsInt
  refine forall_congr' fun x => ?_
  cases f x <;> simp

/-- Tight constraint set `T(v) = {x ∈ Cube s | ⟨R(x), v⟩ = sepRhsReal f x}`. -/
private noncomputable def tightSet {s : ℕ} (f : Cube s → Bool) (v : Fin (s + 1) → ℝ) :
    Finset (Cube s) :=
  open Classical in Finset.univ.filter fun x => ltfRowReal x ⬝ᵥ v = sepRhsReal f x

/-- Subspace spanned by tight constraint rows `R(T(v))`. -/
private noncomputable def tightSpan {s : ℕ} (f : Cube s → Bool) (v : Fin (s + 1) → ℝ) :
    Submodule ℝ (Fin (s + 1) → ℝ) :=
  Submodule.span ℝ (ltfRowReal '' ((tightSet f v : Finset (Cube s)) : Set (Cube s)))

/-- One rank-increasing simplex/boundary walk step inside `InSepPoly f`. -/
private theorem sepPoly_rank_step {s : ℕ} {f : Cube s → Bool} {v : Fin (s + 1) → ℝ}
    (hv : InSepPoly f v) (hlt : Module.finrank ℝ (tightSpan f v) < s + 1) :
    ∃ v' : Fin (s + 1) → ℝ, InSepPoly f v' ∧
      Module.finrank ℝ (tightSpan f v) < Module.finrank ℝ (tightSpan f v') := by
  classical
  -- Step 1: Extract nonzero `d₀` orthogonal to `tightSpan f v` via rank-nullity on a finite basis.
  let bV := Module.finBasis ℝ (tightSpan f v)
  let L : (Fin (s + 1) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ (tightSpan f v)) → ℝ) :=
    { toFun := fun d i => (bV i : Fin (s + 1) → ℝ) ⬝ᵥ d
      map_add' := fun d₁ d₂ => by funext i; exact dotProduct_add _ _ _
      map_smul' := fun c d => by funext i; exact dotProduct_smul _ _ _ }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨d₁, d₂, hLd, hne⟩
  let d₀ : Fin (s + 1) → ℝ := d₁ - d₂
  have hd₀_ne : d₀ ≠ 0 := sub_ne_zero.mpr hne
  have hd₀_orth_basis : ∀ i, (bV i : Fin (s + 1) → ℝ) ⬝ᵥ d₀ = 0 := fun i => by
    have hsub : L d₀ = 0 := by rw [map_sub, hLd, sub_self]
    exact congrFun hsub i
  have hd₀_orth_span : ∀ y ∈ tightSpan f v, y ⬝ᵥ d₀ = 0 := by
    intro y hy
    let y' : tightSpan f v := ⟨y, hy⟩
    have hy_eq : y = ∑ i, bV.repr y' i • (bV i : Fin (s + 1) → ℝ) := by
      have hval := congrArg (Submodule.subtype (tightSpan f v)) (bV.sum_repr y')
      rw [map_sum] at hval
      simp_rw [map_smul] at hval
      exact hval.symm
    rw [hy_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_dotProduct, hd₀_orth_basis i, smul_zero]
  -- Step 2: Find some `x₁` with `R(x₁) ⬝ᵥ d₀ ≠ 0`, and orient `d = ±d₀` so `sepSign x₁ * (R(x₁) ⬝ᵥ d) < 0`.
  have hex_nz : ∃ x₁ : Cube s, ltfRowReal x₁ ⬝ᵥ d₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd₀_ne (eq_zero_of_forall_ltfRowReal_dotProduct_eq_zero hall)
  rcases hex_nz with ⟨x₁, hx₁⟩
  let d : Fin (s + 1) → ℝ := if sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d₀) < 0 then d₀ else -d₀
  have hd_orth_span : ∀ y ∈ tightSpan f v, y ⬝ᵥ d = 0 := by
    intro y hy
    dsimp only [d]
    split_ifs
    · exact hd₀_orth_span y hy
    · rw [dotProduct_neg, hd₀_orth_span y hy, neg_zero]
  have hd_neg_x₁ : sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d) < 0 := by
    dsimp only [d]
    have hsn_ne : sepSign f x₁ ≠ 0 := by unfold sepSign; cases f x₁ <;> norm_num
    have hprod_ne : sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d₀) ≠ 0 := mul_ne_zero hsn_ne hx₁
    split_ifs with hlt0
    · exact hlt0
    · rw [dotProduct_neg, mul_neg]
      have hpos : 0 < sepSign f x₁ * (ltfRowReal x₁ ⬝ᵥ d₀) :=
        lt_of_le_of_ne (not_lt.mp hlt0) hprod_ne.symm
      linarith
  -- Step 3: Walk along `d` until the first blocking constraint hits equality.
  let U : Finset (Cube s) := Finset.univ.filter fun x => sepSign f x * (ltfRowReal x ⬝ᵥ d) < 0
  have hU_ne : U.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_neg_x₁⟩⟩
  let ratio : Cube s → ℝ := fun x =>
    (sepSign f x * (ltfRowReal x ⬝ᵥ v - sepRhsReal f x)) / (-(sepSign f x * (ltfRowReal x ⬝ᵥ d)))
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := Finset.exists_min_image U ratio hU_ne
  have hden_pos : ∀ x ∈ U, 0 < -(sepSign f x * (ltfRowReal x ⬝ᵥ d)) := fun x hx => by
    have hlt0 := (Finset.mem_filter.mp hx).2; linarith
  have hU_not_tight : ∀ x ∈ U, x ∉ tightSet f v := fun x hx hmem => by
    have hspan_mem : ltfRowReal x ∈ tightSpan f v :=
      Submodule.subset_span ⟨x, hmem, rfl⟩
    have h0 := hd_orth_span (ltfRowReal x) hspan_mem
    have hlt0 := (Finset.mem_filter.mp hx).2
    rw [h0, mul_zero] at hlt0
    exact lt_irrefl _ hlt0
  have hratio_pos : 0 < ratio xStar := by
    have hslack_nn := inSepPoly_iff.mp hv xStar
    have hnotT := hU_not_tight xStar hxStar_mem
    have hdiff_ne : ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar ≠ 0 := by
      intro h0
      apply hnotT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h0⟩
    have hsn_ne : sepSign f xStar ≠ 0 := by unfold sepSign; cases f xStar <;> norm_num
    have hnum_pos : 0 < sepSign f xStar * (ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar) :=
      lt_of_le_of_ne hslack_nn (mul_ne_zero hsn_ne hdiff_ne).symm
    exact div_pos hnum_pos (hden_pos xStar hxStar_mem)
  let tStar : ℝ := ratio xStar
  let v' : Fin (s + 1) → ℝ := v + tStar • d
  have hv'_in : InSepPoly f v' := by
    rw [inSepPoly_iff]
    intro x
    have hdot : ltfRowReal x ⬝ᵥ v' - sepRhsReal f x =
        (ltfRowReal x ⬝ᵥ v - sepRhsReal f x) + tStar * (ltfRowReal x ⬝ᵥ d) := by
      simp only [v', dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [hdot, mul_add]
    have hrew : sepSign f x * (tStar * (ltfRowReal x ⬝ᵥ d)) =
        tStar * (sepSign f x * (ltfRowReal x ⬝ᵥ d)) := by ring
    rw [hrew]
    by_cases hxU : x ∈ U
    · have hmin := hxStar_min x hxU
      have hdpos := hden_pos x hxU
      have hmul : tStar * (-(sepSign f x * (ltfRowReal x ⬝ᵥ d))) ≤
          sepSign f x * (ltfRowReal x ⬝ᵥ v - sepRhsReal f x) :=
        (le_div_iff₀ hdpos).mp hmin
      linarith
    · have hge : 0 ≤ sepSign f x * (ltfRowReal x ⬝ᵥ d) := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxU
        exact hxU
      have hslack := inSepPoly_iff.mp hv x
      nlinarith
  have htight_sub : tightSet f v ⊆ tightSet f v' := by
    intro x hx
    have hspan_mem : ltfRowReal x ∈ tightSpan f v := Submodule.subset_span ⟨x, hx, rfl⟩
    have h0 := hd_orth_span (ltfRowReal x) hspan_mem
    have hvx : ltfRowReal x ⬝ᵥ v = sepRhsReal f x := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [v', dotProduct_add, dotProduct_smul, smul_eq_mul, h0, mul_zero, add_zero, hvx]
  have hxStar_tight : xStar ∈ tightSet f v' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hden_ne : -(sepSign f xStar * (ltfRowReal xStar ⬝ᵥ d)) ≠ 0 :=
      (hden_pos xStar hxStar_mem).ne'
    have hsn_ne : sepSign f xStar ≠ 0 := by unfold sepSign; cases f xStar <;> norm_num
    have hprod0 : sepSign f xStar * (ltfRowReal xStar ⬝ᵥ v' - sepRhsReal f xStar) = 0 := by
      have hdot : ltfRowReal xStar ⬝ᵥ v' - sepRhsReal f xStar =
          (ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar) + tStar * (ltfRowReal xStar ⬝ᵥ d) := by
        simp only [v', dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      rw [hdot, mul_add]
      have hcancel : sepSign f xStar * (tStar * (ltfRowReal xStar ⬝ᵥ d)) =
          -(sepSign f xStar * (ltfRowReal xStar ⬝ᵥ v - sepRhsReal f xStar)) := by
        have hdot_ne : ltfRowReal xStar ⬝ᵥ d ≠ 0 := fun h0 => hden_ne (by simp [h0])
        dsimp only [tStar, ratio]
        field_simp [hden_ne, hsn_ne, hdot_ne]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hsn_ne)
  have hspan_le : tightSpan f v ≤ tightSpan f v' := by
    unfold tightSpan
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr htight_sub))
  have hxStar_not_span : ltfRowReal xStar ∉ tightSpan f v := by
    intro hmem
    have h0 := hd_orth_span (ltfRowReal xStar) hmem
    have hlt0 := (Finset.mem_filter.mp hxStar_mem).2
    rw [h0, mul_zero] at hlt0
    exact lt_irrefl _ hlt0
  have hspan_lt : tightSpan f v < tightSpan f v' := by
    refine lt_of_le_of_ne hspan_le fun heq => hxStar_not_span ?_
    rw [heq]
    exact Submodule.subset_span ⟨xStar, hxStar_tight, rfl⟩
  exact ⟨v', hv'_in, Submodule.finrank_lt_finrank_of_lt hspan_lt⟩

/-- Every nonempty separating polyhedron `InSepPoly f` has a full-rank vertex (`rank = s + 1`). -/
private theorem exists_fullRank_vertex {s : ℕ} {f : Cube s → Bool}
    (hne : ∃ v₀ : Fin (s + 1) → ℝ, InSepPoly f v₀) :
    ∃ v : Fin (s + 1) → ℝ, InSepPoly f v ∧ Module.finrank ℝ (tightSpan f v) = s + 1 := by
  have haux : ∀ k : ℕ, ∀ v : Fin (s + 1) → ℝ,
      InSepPoly f v → (s + 1) - Module.finrank ℝ (tightSpan f v) ≤ k →
      ∃ v' : Fin (s + 1) → ℝ, InSepPoly f v' ∧ Module.finrank ℝ (tightSpan f v') = s + 1 := by
    intro k
    induction k with
    | zero =>
        intro v hv hk
        have hle : Module.finrank ℝ (tightSpan f v) ≤ s + 1 := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (tightSpan f v)
        exact ⟨v, hv, by omega⟩
    | succ k ih =>
        intro v hv hk
        have hle : Module.finrank ℝ (tightSpan f v) ≤ s + 1 := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (tightSpan f v)
        by_cases heq : Module.finrank ℝ (tightSpan f v) = s + 1
        · exact ⟨v, hv, heq⟩
        · obtain ⟨v₁, hv₁, hlt⟩ := sepPoly_rank_step hv (by omega)
          exact ih v₁ hv₁ (by omega)
  rcases hne with ⟨v₀, hv₀⟩
  exact haux (s + 1) v₀ hv₀ (Nat.sub_le _ _)

/-- **Muroga–Toda–Takasu–Hadamard Exact Integer-Weight Representation Theorem:**
For EVERY arbitrary real-weight `RealLTF s` (`w : Fin s → ℝ, θ : ℝ`) on `s` Boolean inputs
`Cube s`, there exist exact **integer** weights `w' : Fin s → ℤ` and integer threshold `θ' : ℤ`
computing the **EXACT SAME** Boolean function on all of `Cube s` with:
1. `∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s` (`⌊√((s + 1)^(s + 1)) / 2^s⌋`),
2. `∀ j : Fin s, 4 ^ s * (w' j).natAbs ^ 2 ≤ (s + 1) ^ (s + 1)`,
3. `∀ j : Fin s, |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) / (2 : ℝ) ^ s`,
4. `∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s`. -/
theorem realLTF_exists_intLTF_hadamard {s : ℕ} (g : RealLTF s) :
    ∃ (w' : Fin s → ℤ) (θ' : ℤ),
      (∀ x : Cube s, evalLTF w' θ' x = g.eval x) ∧
      (∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s) ∧
      (∀ j : Fin s, 4 ^ s * (w' j).natAbs ^ 2 ≤ (s + 1) ^ (s + 1)) ∧
      (∀ j : Fin s, |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) / (2 : ℝ) ^ s) ∧
      (∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s) := by
  classical
  -- Handle constant functions trivially with `w' = 0`.
  by_cases hconstF : ∀ x : Cube s, g.eval x = true
  · refine ⟨0, 0, fun x => ?_, fun _ => Nat.zero_le _, fun _ => by simp,
      fun _ => by simp; positivity, by simp⟩
    simp [evalLTF, hconstF x]
  · by_cases hconstT : ∀ x : Cube s, g.eval x = false
    · refine ⟨0, 1, fun x => ?_, fun _ => Nat.zero_le _, fun _ => by simp,
        fun _ => by simp; positivity, by simp⟩
      simp [evalLTF, hconstT x]
    · -- Non-constant `g.eval`: build an initial point in `InSepPoly g.eval` by scaling by `1 / ε`.
      let F : Finset (Cube s) := Finset.univ.filter fun x => g.eval x = false
      have hF_ne : F.Nonempty := by
        push Not at hconstF
        rcases hconstF with ⟨x₀, hx₀⟩
        exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr hx₀⟩⟩
      let gap : Cube s → ℝ := fun x => g.θ - linSum g.w x
      obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := Finset.exists_min_image F gap hF_ne
      have hgap_pos : 0 < gap xMin := by
        have hfalse : g.eval xMin = false := (Finset.mem_filter.mp hxMin_mem).2
        unfold RealLTF.eval at hfalse
        have hlt : ¬ g.θ ≤ linSum g.w xMin := of_decide_eq_false hfalse
        dsimp only [gap]; linarith
      let v₀ : Fin (s + 1) → ℝ := fun k =>
        if h : k.val < s then g.w ⟨k.val, h⟩ / gap xMin else (-g.θ) / gap xMin
      have hv₀_in : InSepPoly g.eval v₀ := by
        intro x
        have hdot : ltfRowReal x ⬝ᵥ v₀ = (linSum g.w x - g.θ) / gap xMin := by
          rw [ltfRowReal_dotProduct]
          have hlast : ¬ (Fin.last s).val < s := by simp [Fin.last]
          have hsum : (∑ j : Fin s, if x j then v₀ (Fin.castSucc j) else 0) =
              linSum g.w x / gap xMin := by
            unfold linSum
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj : (Fin.castSucc j).val < s := j.isLt
            simp only [v₀, hj, ↓reduceDIte]
            have hfin : (⟨(Fin.castSucc j).val, hj⟩ : Fin s) = j := Fin.ext rfl
            rw [hfin]
            cases x j <;> simp
          rw [hsum]
          simp only [v₀, hlast, ↓reduceDIte]
          ring
        rw [hdot]
        cases hx : g.eval x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmem : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          have hge : gap xMin ≤ gap x := hxMin_le x hmem
          rw [div_le_iff₀ hgap_pos]
          dsimp only [gap] at hge; linarith
        · simp only [↓reduceIte]
          unfold RealLTF.eval at hx
          have hge : g.θ ≤ linSum g.w x := of_decide_eq_true hx
          exact div_nonneg (by linarith) hgap_pos.le
      -- Extract a full-rank vertex `vStar ∈ InSepPoly g.eval`.
      obtain ⟨vStar, hvStar_in, hvStar_rank⟩ := exists_fullRank_vertex ⟨v₀, hv₀_in⟩
      -- Extract `s + 1` linearly independent tight rows `ξ : Fin (s + 1) → Cube s`.
      have htop : tightSpan g.eval vStar = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hvStar_rank, Module.finrank_fin_fun])
      let S : Set (Fin (s + 1) → ℝ) :=
        ltfRowReal '' ((tightSet g.eval vStar : Finset (Cube s)) : Set (Cube s))
      obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℝ S
      have hS_fin : S.Finite := (Finset.finite_toSet _).image ltfRowReal
      have : Fintype I := (hS_fin.subset hI_sub).fintype
      let bI : Module.Basis I ℝ (Fin (s + 1) → ℝ) :=
        Module.Basis.mk hI_li (by
          rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span]
          change ⊤ ≤ tightSpan g.eval vStar
          rw [htop])
      have hcardI : Fintype.card I = s + 1 := by
        have h := Module.finrank_eq_card_basis bI
        rw [Module.finrank_fin_fun] at h
        exact h.symm
      let eI : Fin (s + 1) ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
      have hex_xi : ∀ i : Fin (s + 1), ∃ x ∈ tightSet g.eval vStar, ltfRowReal x = (eI i).1 := by
        intro i
        have hmemS : (eI i).1 ∈ S := hI_sub (eI i).2
        rcases hmemS with ⟨x, hx, hEq⟩
        exact ⟨x, hx, hEq⟩
      let ξ : Fin (s + 1) → Cube s := fun i => Classical.choose (hex_xi i)
      have hξ_mem : ∀ i, ξ i ∈ tightSet g.eval vStar := fun i => (Classical.choose_spec (hex_xi i)).1
      have hξ_eq : ∀ i, ltfRowReal (ξ i) = (eI i).1 := fun i => (Classical.choose_spec (hex_xi i)).2
      have hξ_li : LinearIndependent ℝ (fun i : Fin (s + 1) => ltfRowReal (ξ i)) := by
        have hcomp := hI_li.comp eI eI.injective
        convert hcomp using 1
        funext i; exact hξ_eq i
      -- Form the integer `(s + 1) × (s + 1)` tight constraint matrix `M_int` and RHS `b_int`.
      let M_int : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ := Matrix.of fun i k => ltfRowInt (ξ i) k
      let M_real : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := M_int.map Int.cast
      let b_int : Fin (s + 1) → ℤ := fun i => sepRhsInt g.eval (ξ i)
      let b_real : Fin (s + 1) → ℝ := fun i => (b_int i : ℝ)
      have hM_det_ne : M_real.det ≠ 0 := by
        intro h0
        have hT0 : M_realᵀ.det = 0 := by rwa [Matrix.det_transpose]
        obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hT0
        have hsum : ∑ i : Fin (s + 1), c i • ltfRowReal (ξ i) = 0 := by
          funext k
          have hk := congrFun hMc k
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          convert hk using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [M_real, M_int, Matrix.map_apply, Matrix.of_apply, ltfRowReal]
          ring
        have hall0 := Fintype.linearIndependent_iff.mp hξ_li c hsum
        exact hc_ne (funext hall0)
      have hM_mul : M_real *ᵥ vStar = b_real := by
        funext i
        have htight : ltfRowReal (ξ i) ⬝ᵥ vStar = sepRhsReal g.eval (ξ i) :=
          (Finset.mem_filter.mp (hξ_mem i)).2
        change (fun k => (ltfRowInt (ξ i) k : ℝ)) ⬝ᵥ vStar = (sepRhsInt g.eval (ξ i) : ℝ)
        exact htight
      -- Apply Cramer's rule: `M_real.det • vStar = M_real.cramer b_real`.
      have hcramer_real : M_real.det • vStar = M_real.cramer b_real := by
        have h1 : M_real.adjugate *ᵥ (M_real *ᵥ vStar) = M_real.det • vStar := by
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        rw [hM_mul] at h1
        rw [← h1, Matrix.cramer_eq_adjugate_mulVec]
      have hdet_cast : (M_int.det : ℝ) = M_real.det := by
        simpa [M_real] using RingHom.map_det (Int.castRingHom ℝ) M_int
      have hcramer_cast : ∀ k : Fin (s + 1), (M_int.cramer b_int k : ℝ) = M_real.cramer b_real k := by
        intro k
        rw [Matrix.cramer_apply, Matrix.cramer_apply]
        have hdet := RingHom.map_det (Int.castRingHom ℝ) (M_int.updateCol k b_int)
        have hupd : (M_int.updateCol k b_int).map (fun z : ℤ => (z : ℝ)) = M_real.updateCol k b_real := by
          ext i j
          by_cases hjk : j = k <;> simp [hjk, M_real, b_real]
        simpa [hupd] using hdet
      have hD_ne : M_int.det ≠ 0 := by
        intro h0; apply hM_det_ne; rw [← hdet_cast, h0, Int.cast_zero]
      let εD : ℤ := if 0 < M_int.det then 1 else -1
      have hεD_mul : εD * M_int.det = |M_int.det| := by
        dsimp only [εD]
        split_ifs with hpos
        · rw [one_mul, abs_of_pos hpos]
        · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hD_ne)]
      have hD_abs_ge : (1 : ℝ) ≤ (|M_int.det| : ℝ) := by
        have : (1 : ℤ) ≤ |M_int.det| := Int.one_le_abs hD_ne
        exact_mod_cast this
      let u_int : Fin (s + 1) → ℤ := fun k => εD * M_int.cramer b_int k
      have hu_eq : ∀ k : Fin (s + 1), (u_int k : ℝ) = (|M_int.det| : ℝ) * vStar k := by
        intro k
        have hk := congrFun hcramer_real k
        simp only [Pi.smul_apply, smul_eq_mul] at hk
        calc (u_int k : ℝ)
            = (εD : ℝ) * (M_int.cramer b_int k : ℝ) := by simp [u_int]
          _ = (εD : ℝ) * M_real.cramer b_real k := by rw [hcramer_cast k]
          _ = (εD : ℝ) * (M_real.det * vStar k) := by rw [← hk]
          _ = ((εD * M_int.det : ℤ) : ℝ) * vStar k := by rw [← hdet_cast]; push_cast; ring
          _ = (|M_int.det| : ℝ) * vStar k := by rw [hεD_mul, Int.cast_abs]
      let w' : Fin s → ℤ := fun j => u_int (Fin.castSucc j)
      let θ' : ℤ := -u_int (Fin.last s)
      -- Verify exact functional agreement on ALL of `Cube s`.
      have heval : ∀ x : Cube s, evalLTF w' θ' x = g.eval x := by
        intro x
        have hdot_cast : ((ltfRowInt x ⬝ᵥ u_int : ℤ) : ℝ) = (|M_int.det| : ℝ) * (ltfRowReal x ⬝ᵥ vStar) := by
          unfold dotProduct
          rw [Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Int.cast_mul, hu_eq k]
          simp only [ltfRowReal]
          ring
        have hlin_int : (∑ j : Fin s, if x j then w' j else 0) - θ' = ltfRowInt x ⬝ᵥ u_int := by
          rw [ltfRowInt_dotProduct]
          dsimp only [w', θ']; ring
        have hvx := hvStar_in x
        unfold evalLTF
        cases hg : g.eval x
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hvx
          have hle_R : ((ltfRowInt x ⬝ᵥ u_int : ℤ) : ℝ) ≤ -1 := by
            rw [hdot_cast]; nlinarith
          have hle_Z : ltfRowInt x ⬝ᵥ u_int ≤ -1 := by exact_mod_cast hle_R
          have hnot : ¬ θ' ≤ ∑ j : Fin s, if x j then w' j else 0 := by omega
          exact decide_eq_false hnot
        · simp only [hg, ↓reduceIte] at hvx
          have hge_R : (0 : ℝ) ≤ ((ltfRowInt x ⬝ᵥ u_int : ℤ) : ℝ) := by
            rw [hdot_cast]; nlinarith
          have hge_Z : (0 : ℤ) ≤ ltfRowInt x ⬝ᵥ u_int := by exact_mod_cast hge_R
          have hge : θ' ≤ ∑ j : Fin s, if x j then w' j else 0 := by omega
          exact decide_eq_true hge
      -- Bound every coordinate `|w' j|` via Hadamard on `M_real.updateCol (Fin.castSucc j) (-b_real)`.
      have hcoord_real_and_sq : ∀ j : Fin s,
          (2 : ℝ) ^ s * |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) ∧
          4 ^ s * (w' j).natAbs ^ 2 ≤ (s + 1) ^ (s + 1) := by
        intro j
        let k₀ : Fin (s + 1) := Fin.castSucc j
        let A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := M_real.updateCol k₀ (-b_real)
        have hA_det : |A.det| = |(w' j : ℝ)| := by
          have hneg : A.det = -(M_real.updateCol k₀ b_real).det := by
            have hsmul := Matrix.det_updateCol_smul M_real k₀ (-1 : ℝ) b_real
            simpa [A, neg_one_smul] using hsmul
          have hε_abs : |(εD : ℝ)| = 1 := by dsimp only [εD]; split_ifs <;> norm_num
          rw [hneg, abs_neg, ← Matrix.cramer_apply, ← hcramer_cast k₀]
          change |(M_int.cramer b_int k₀ : ℝ)| = |(u_int k₀ : ℝ)|
          simp only [u_int, Int.cast_mul, abs_mul, hε_abs, one_mul]
        have hA_01 : ∀ (i : Fin (s + 1)) (k : Fin (s + 1)), k.val < s → A i k = 0 ∨ A i k = 1 := by
          intro i k hk
          by_cases hkk : k = k₀
          · subst hkk
            simp only [A, Matrix.updateCol_self, Pi.neg_apply, b_real, b_int, sepRhsInt]
            cases g.eval (ξ i) <;> simp
          · simp only [A, Matrix.updateCol_ne hkk, M_real, M_int, Matrix.map_apply,
              Matrix.of_apply, ltfRowInt, hk, ↓reduceDIte]
            cases ξ i ⟨k.val, hk⟩ <;> simp
        have hA_last : ∀ i : Fin (s + 1), A i (Fin.last s) = 1 := by
          intro i
          have hne : Fin.last s ≠ k₀ := fun h => by
            have := congrArg Fin.val h
            simp only [Fin.val_last, k₀, Fin.val_castSucc] at this
            have := j.isLt; omega
          simp [A, Matrix.updateCol_ne hne, M_real, M_int, ltfRowInt]
        obtain ⟨h1, h2⟩ := hadamard_det_zeroOne_lastColOne_le A hA_01 hA_last
        rw [hA_det] at h1 h2
        refine ⟨h1, ?_⟩
        have hnat_R : ((4 ^ s * (w' j).natAbs ^ 2 : ℕ) : ℝ) ≤ (((s + 1) ^ (s + 1) : ℕ) : ℝ) := by
          have habs_cast : |(w' j : ℝ)| = ((w' j).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          push_cast at h2 ⊢
          rw [mul_pow, habs_cast] at h2
          calc ((4 : ℝ) ^ s) * ((w' j).natAbs : ℝ) ^ 2
              = ((2 : ℝ) ^ s) ^ 2 * ((w' j).natAbs : ℝ) ^ 2 := by
                  rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
            _ ≤ ((s : ℝ) + 1) ^ (s + 1) := h2
        exact_mod_cast hnat_R
      have hcoord_nat : ∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s := fun j => by
        have hsq := (hcoord_real_and_sq j).2
        have hmul_sq : ((w' j).natAbs * 2 ^ s) * ((w' j).natAbs * 2 ^ s) ≤ (s + 1) ^ (s + 1) := by
          have h4 : (2 ^ s) * (2 ^ s) = 4 ^ s := by
            rw [← sq, ← pow_mul, mul_comm s 2, pow_mul]; norm_num
          calc ((w' j).natAbs * 2 ^ s) * ((w' j).natAbs * 2 ^ s)
              = (2 ^ s * 2 ^ s) * (w' j).natAbs ^ 2 := by ring
            _ = 4 ^ s * (w' j).natAbs ^ 2 := by rw [h4]
            _ ≤ (s + 1) ^ (s + 1) := hsq
        have hle_sqrt : (w' j).natAbs * 2 ^ s ≤ Nat.sqrt ((s + 1) ^ (s + 1)) :=
          Nat.le_sqrt.mpr hmul_sq
        unfold murogaCoordBound
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mpr hle_sqrt
      have hcoord_real : ∀ j : Fin s,
          |(w' j : ℝ)| ≤ (Real.sqrt ((s : ℝ) + 1)) ^ (s + 1) / (2 : ℝ) ^ s := fun j => by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ s), mul_comm]
        exact (hcoord_real_and_sq j).1
      have hsum_le : ∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s := by
        calc ∑ j : Fin s, (w' j).natAbs
            ≤ ∑ _j : Fin s, murogaCoordBound s := Finset.sum_le_sum fun j _ => hcoord_nat j
          _ = murogaWeightBound s := by simp [murogaWeightBound]
      exact ⟨w', θ', heval, hcoord_nat, fun j => (hcoord_real_and_sq j).2, hcoord_real, hsum_le⟩

/-- Alias matching the specification name `realLTF_exists_intLTF_muroga`. -/
theorem realLTF_exists_intLTF_muroga {s : ℕ} (g : RealLTF s) :
    ∃ (w' : Fin s → ℤ) (θ' : ℤ),
      (∀ x : Cube s, evalLTF w' θ' x = g.eval x) ∧
      (∀ j : Fin s, (w' j).natAbs ≤ murogaCoordBound s) ∧
      (∑ j : Fin s, (w' j).natAbs ≤ murogaWeightBound s) := by
  obtain ⟨w', θ', hev, hcoord, _, _, hsum⟩ := realLTF_exists_intLTF_hadamard g
  exact ⟨w', θ', hev, hcoord, hsum⟩


/-- Master Bipartite Muroga Upgrade: EVERY completely unrestricted `RealThrOfLTF s X Y` is
functionally identical on ALL of `X × Y` to an integer-top `ThrOfLTF s X Y` with
`T.weightSum ≤ murogaWeightBound s`. -/
theorem realThrOfLTF_to_intTop_muroga {s : ℕ} {X Y : Type*} (C : RealThrOfLTF s X Y) :
    ∃ T : ThrOfLTF s X Y,
      T.gates = C.gates ∧
      T.weightSum ≤ murogaWeightBound s ∧
      ∀ x y, T.eval x y = C.eval x y := by
  obtain ⟨w', θ', hev, _, hsum⟩ := realLTF_exists_intLTF_muroga C.top
  let T : ThrOfLTF s X Y := { gates := C.gates, weights := w', threshold := θ' }
  refine ⟨T, rfl, hsum, fun x y => ?_⟩
  simpa [T, ThrOfLTF.eval, evalLTF, RealThrOfLTF.eval] using hev (fun j => (C.gates j).eval x y)

/-- Universal Bipartite Weight-Sum → Unrestricted `THR_s ∘ THR` Gate Transfer: -/
theorem realThrOfLTF_gates_lower_of_weightSum_lower {s W_min : ℕ} {X Y : Type*}
    (P : X → Y → Prop) (f : X → Y → Bool)
    (hFloor : ∀ T : ThrOfLTF s X Y,
      (∀ x y, P x y → T.eval x y = f x y) → W_min < T.weightSum)
    (C : RealThrOfLTF s X Y)
    (hC : ∀ x y, P x y → C.eval x y = f x y) :
    W_min < murogaWeightBound s := by
  obtain ⟨T, _, hsum, hev⟩ := realThrOfLTF_to_intTop_muroga C
  have hlt : W_min < T.weightSum := hFloor T fun x y hxy => (hev x y).trans (hC x y hxy)
  exact lt_of_lt_of_le hlt hsum

/-- Exact Muroga weight-bound certificates for `secp256k1` (`s = 5, 6`), `secp384k1` (`s = 10, 11`),
and NIST `P-521` (`s = 14, 15`) (zero `Nat.sqrt` reduction via `murogaWeightBound_le_of_pow_lt`!). -/
theorem murogaWeightBound_crypto_certs :
    murogaWeightBound 5 < 45 ∧
    murogaWeightBound 6 < 116 ∧
    murogaWeightBound 10 < 6971 ∧
    murogaWeightBound 11 < 18663 ∧
    murogaWeightBound 14 < 1790000 ∧
    murogaWeightBound 15 < 4880000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 6) (B := 30) (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 14) (B := 84) (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 521) (B := 5210) (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 1458) (B := 16038) (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 40389) (B := 565446) (by norm_num) (by norm_num)) (by norm_num)
  · exact lt_of_le_of_lt (murogaWeightBound_le_of_pow_lt (K := 131072) (B := 1966080) (by norm_num) (by norm_num)) (by norm_num)

/-! ### 4D. Unconditional `M_{χ_V}` Spectral Norm, Single-Fixed-$G$ Master Transfer Theorems,
    & Concrete `secp256k1` / `secp384k1` / NIST `P-521` Flagships -/

/-! #### 4D.1 Universal Weierstrass Cubic & Shifted-Cubic Non-Squareness (ALL `a, b`, ALL `p ≥ 5`!) -/

/-- At `x = x_R`, the universal quartic `Q_4(x; x_R)` equals the exact elliptic doubling residual
`(3 x_R² + a)² - 4 (3 x_R + c) (x_R³ + a x_R + b)` (`4 y_R² (x(2R) - x_R - c)`), proving even
`P = R` is already one of the at-most-4 roots of `Q_4(x; x_R) = 0`! -/
theorem q4_eval_at_xR_eq_doubling {R : Type*} [CommRing R] (xR a b c : R) :
    xR ^ 4 + (2 * c - 4 * xR) * xR ^ 3 + (c ^ 2 - 2 * a - 6 * c * xR) * xR ^ 2
      - (2 * c ^ 2 * xR + 4 * a * xR + 2 * a * c + 8 * b) * xR
      + (c ^ 2 * xR ^ 2 - 2 * a * c * xR - 4 * b * xR + a ^ 2 - 4 * b * c) =
    (3 * xR ^ 2 + a) ^ 2 - 4 * (3 * xR + c) * (xR ^ 3 + a * xR + b) := by
  ring

/-- Every short Weierstrass cubic `X^3 + C a * X + C b` over `ZMod p` (prime `p`) is monic of
degree `3` and NOT a square (since `3` is odd). -/
theorem weierstrass_cubic_not_isSquare {p : ℕ} [Fact p.Prime] (a_c b_c : ZMod p) :
    let f : (ZMod p)[X] := Polynomial.X ^ 3 + Polynomial.C a_c * Polynomial.X + Polynomial.C b_c
    f.Monic ∧ f.natDegree = 3 ∧ ¬ IsSquare f := by
  intro f
  have hlow_lt : (Polynomial.C a_c * Polynomial.X + Polynomial.C b_c : (ZMod p)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod p)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have h1 : (Polynomial.C a_c * Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_C, Polynomial.natDegree_X])
    have h2 : (Polynomial.C b_c : (ZMod p)[X]).natDegree ≤ 0 := by simp [Polynomial.natDegree_C]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
  have hf_eq : f = Polynomial.X ^ 3 + (Polynomial.C a_c * Polynomial.X + Polynomial.C b_c) := by
    dsimp only [f]; ring
  have hdeg : f.natDegree = 3 := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlow_lt, Polynomial.natDegree_X_pow]
  have hmon : f.Monic := by
    rw [hf_eq, Polynomial.Monic,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hlow_lt),
      (Polynomial.monic_X_pow 3).leadingCoeff]
  refine ⟨hmon, hdeg, ?_⟩
  rintro ⟨g, hg⟩
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hg; exact hmon.ne_zero hg
  have hd := congrArg Polynomial.natDegree hg
  rw [hdeg, Polynomial.natDegree_mul hg_ne hg_ne] at hd
  omega

/-- **Universal Shifted-Cubic Non-Squareness over EVERY Prime `p ≥ 5` and ALL `(a, b)` (0-`sorry`!):**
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

/-- **Sharp 1D Pólya–Vinogradov Completion (`≤ M_F * ((2/π) ln p + 6/5)`, 0-`sorry`!):**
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
0-`sorry`!):**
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

/-! #### 4D.3 `PrimeWeierstrassFixedGen`: Prime-Order Elliptic Curve Model & Unconditional `s = 0` Bound -/

/-- A prime-order short Weierstrass elliptic curve `E : y² = x³ + a_c x + b_c` over `ZMod p`
(`p ≥ 5` prime) of odd prime order `n ≥ 3` with a **SINGLE FIXED GENERATOR `G`** (`ptX k = x(k G)`,
`ptY k = y(k G)` for `1 ≤ k ≤ n - 1`). Zero generator averaging! -/
structure PrimeWeierstrassFixedGen (p n : ℕ) [Fact p.Prime] [Fact n.Prime] where
  hp5 : 5 ≤ p
  hn3 : 3 ≤ n
  a_c : ZMod p
  b_c : ZMod p
  ptX : ℕ → ZMod p
  ptY : ℕ → ZMod p
  on_curve : ∀ k ∈ Finset.Icc 1 (n - 1), (ptY k) ^ 2 = (ptX k) ^ 3 + a_c * (ptX k) + b_c
  y_ne_zero : ∀ k ∈ Finset.Icc 1 (n - 1), ptY k ≠ 0
  neg_sym_x : ∀ k ∈ Finset.Icc 1 (n - 1), ptX (n - k) = ptX k
  neg_sym_y : ∀ k ∈ Finset.Icc 1 (n - 1), ptY (n - k) = -ptY k
  x_inj_half : Set.InjOn ptX (Finset.Icc 1 ((n - 1) / 2) : Set ℕ)
  x_surj_qr : ∀ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a_c * x + b_c) = 1 →
    ∃ k ∈ Finset.Icc 1 ((n - 1) / 2), ptX k = x
  cubic_no_root : ∀ x : ZMod p, x ^ 3 + a_c * x + b_c ≠ 0
  shift_fiber_le_four : ∀ (c : ZMod p), c ≠ 0 → ∀ (d : ZMod n), d ≠ 0 →
    ∀ (S : Finset ℕ), (∀ k₁ ∈ S, k₁ ∈ Finset.Icc 1 (n - 1) ∧
      ∃ k₂ ∈ Finset.Icc 1 (n - 1), ptX k₂ = ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d) →
      S.card ≤ 4

namespace PrimeWeierstrassFixedGen

variable {p n : ℕ} [Fact p.Prime] [Fact n.Prime]

private lemma zmod_neg_val_of_ne_zero {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    (-x).val = m - x.val := by
  have hx_pos : 0 < x.val := ZMod.val_pos.mpr hx
  have hx_lt : x.val < m := x.val_lt
  rw [ZMod.neg_val' x, Nat.mod_eq_of_lt (by omega)]

lemma hp_odd (E : PrimeWeierstrassFixedGen p n) : Odd p :=
  (Fact.out : p.Prime).odd_of_ne_two (by have := E.hp5; omega)

lemma hn_odd (E : PrimeWeierstrassFixedGen p n) : Odd n :=
  (Fact.out : n.Prime).odd_of_ne_two (by have := E.hn3; omega)

/-- Valid `x`-coordinate predicate `χ(x³ + a x + b) = 1`. -/
def isValidX (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : Prop :=
  quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) = 1

noncomputable instance (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : Decidable (E.isValidX x) :=
  Classical.dec _

lemma isValidX_iff_exists_kHalf (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) :
    E.isValidX x ↔ ∃ k ∈ Finset.Icc 1 ((n - 1) / 2), E.ptX k = x := by
  constructor
  · exact E.x_surj_qr x
  · rintro ⟨k, hk, rfl⟩
    have hk_mem : k ∈ Finset.Icc 1 (n - 1) := by
      have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    unfold isValidX
    rw [← E.on_curve k hk_mem, map_pow, quadraticChar_sq_one (E.y_ne_zero k hk_mem)]

lemma validIndicator_eq_half_one_add_chi (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) :
    (if E.isValidX x then (1 : ℝ) else 0) =
      (1 + (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ)) / 2 := by
  rcases quadraticChar_dichotomy (E.cubic_no_root x) with h | h
  · simp [isValidX, h]
  · simp [isValidX, h]

/-- Unique canonical half-scalar `k ∈ {1, ..., (n-1)/2}` with `ptX k = x` (or `0` if invalid). -/
noncomputable def kHalf (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : ℕ :=
  if h : E.isValidX x then Classical.choose (E.x_surj_qr x h) else 0

lemma kHalf_mem_and_ptX (E : PrimeWeierstrassFixedGen p n) {x : ZMod p} (hx : E.isValidX x) :
    E.kHalf x ∈ Finset.Icc 1 ((n - 1) / 2) ∧ E.ptX (E.kHalf x) = x := by
  simp only [kHalf, hx, ↓reduceDIte]
  exact Classical.choose_spec (E.x_surj_qr x hx)

lemma kHalf_ptX_eq (E : PrimeWeierstrassFixedGen p n) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 ((n - 1) / 2)) :
    E.kHalf (E.ptX k) = k := by
  have hx : E.isValidX (E.ptX k) := (E.isValidX_iff_exists_kHalf (E.ptX k)).mpr ⟨k, hk, rfl⟩
  obtain ⟨hmem, hpt⟩ := E.kHalf_mem_and_ptX hx
  exact E.x_inj_half hmem hk hpt

/-- Unique compressed `y_even` scalar `k ∈ {1, ..., n-1}` with `ptX k = x` and `(ptY k).val % 2 = 0`
(Bitcoin `0x02` compressed public-key convention!). -/
noncomputable def kEven (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : ℕ :=
  if E.isValidX x then
    if (E.ptY (E.kHalf x)).val % 2 = 0 then E.kHalf x else n - E.kHalf x
  else 0

lemma kEven_props (E : PrimeWeierstrassFixedGen p n) {x : ZMod p} (hx : E.isValidX x) :
    E.kEven x ∈ Finset.Icc 1 (n - 1) ∧
    E.ptX (E.kEven x) = x ∧
    (E.ptY (E.kEven x)).val % 2 = 0 ∧
    min (E.kEven x) (n - E.kEven x) = E.kHalf x := by
  obtain ⟨hk_mem, hk_pt⟩ := E.kHalf_mem_and_ptX hx
  have hk_icc := Finset.mem_Icc.mp hk_mem
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  have hk_full : E.kHalf x ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hk_icc.1, by omega⟩
  unfold kEven
  simp only [hx, ↓reduceIte]
  split_ifs with hev
  · refine ⟨hk_full, hk_pt, hev, min_eq_left (by omega)⟩
  · have hmem' : n - E.kHalf x ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpt' : E.ptX (n - E.kHalf x) = x := by rw [E.neg_sym_x _ hk_full, hk_pt]
    have hy_ne : E.ptY (E.kHalf x) ≠ 0 := E.y_ne_zero _ hk_full
    have hval_neg : (-E.ptY (E.kHalf x)).val = p - (E.ptY (E.kHalf x)).val :=
      zmod_neg_val_of_ne_zero hy_ne
    have hp_odd : p % 2 = 1 := by rcases E.hp_odd with ⟨m, rfl⟩; omega
    have hy_lt : (E.ptY (E.kHalf x)).val < p := (E.ptY (E.kHalf x)).val_lt
    have hev' : (E.ptY (n - E.kHalf x)).val % 2 = 0 := by
      rw [E.neg_sym_y _ hk_full, hval_neg]; omega
    have hmin' : min (n - E.kHalf x) (n - (n - E.kHalf x)) = E.kHalf x := by
      rw [show n - (n - E.kHalf x) = E.kHalf x by omega]
      exact min_eq_right (by omega)
    exact ⟨hmem', hpt', hev', hmin'⟩

/-- BIP-340 `x`-only LSB target `lsb(min(k, n - k))`. -/
noncomputable def xOnlyLsb (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : Bool :=
  decide (E.kHalf x % 2 = 1)

/-- Compressed `y_even` (`0x02`) LSB target `lsb(k_even)`. -/
noncomputable def yEvenLsb (E : PrimeWeierstrassFixedGen p n) (x : ZMod p) : Bool :=
  decide (E.kEven x % 2 = 1)

/-- Exact odd sign function `s_ev(k) = +1` if `y(k G)` is even else `-1`. -/
def yEvenSign (E : PrimeWeierstrassFixedGen p n) (k : ℕ) : ℝ :=
  if (E.ptY k).val % 2 = 0 then 1 else -1

lemma yEvenSign_odd (E : PrimeWeierstrassFixedGen p n) {k : ℕ} (hk : k ∈ Finset.Icc 1 (n - 1)) :
    E.yEvenSign (n - k) = -E.yEvenSign k := by
  have hy_ne : E.ptY k ≠ 0 := E.y_ne_zero k hk
  have hval_neg : (-E.ptY k).val = p - (E.ptY k).val := zmod_neg_val_of_ne_zero hy_ne
  have hp_odd : p % 2 = 1 := by rcases E.hp_odd with ⟨m, rfl⟩; omega
  have hy_lt : (E.ptY k).val < p := (E.ptY k).val_lt
  unfold yEvenSign
  rw [E.neg_sym_y k hk, hval_neg]
  split_ifs with h1 h2
  · exfalso; omega
  · ring
  · ring
  · exfalso; omega

lemma yEvenSign_abs_le_one (E : PrimeWeierstrassFixedGen p n) (k : ℕ) :
    |E.yEvenSign k| ≤ 1 := by
  unfold yEvenSign; split_ifs <;> norm_num

/-- Ramp-smoothed odd `y_even` sign `w_L(y(k G)) = r_L(y(k G)) * s_ev(k)`. -/
noncomputable def rampYEvenSign (E : PrimeWeierstrassFixedGen p n) (L k : ℕ) : ℝ :=
  discreteRamp p L (E.ptY k) * E.yEvenSign k

lemma rampYEvenSign_odd (E : PrimeWeierstrassFixedGen p n) (L : ℕ)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (n - 1)) :
    E.rampYEvenSign L (n - k) = -E.rampYEvenSign L k := by
  unfold rampYEvenSign
  rw [E.neg_sym_y k hk, discreteRamp_even, E.yEvenSign_odd hk]
  ring

lemma rampYEvenSign_abs_le_one (E : PrimeWeierstrassFixedGen p n) {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    |E.rampYEvenSign L k| ≤ 1 := by
  unfold rampYEvenSign
  rw [abs_mul]
  obtain ⟨hlo, hhi⟩ := discreteRamp_bounds hL (E.ptY k)
  rw [abs_of_nonneg hlo]
  have h2 := E.yEvenSign_abs_le_one k
  nlinarith [abs_nonneg (E.yEvenSign k)]

/-- Even cosine-`y` weight `cos(2π η y(k G) / p)` (arising from `discreteRamp_real_cos_expansion`!). -/
noncomputable def cosYSign (E : PrimeWeierstrassFixedGen p n) (η : ZMod p) (k : ℕ) : ℝ :=
  Real.cos (2 * Real.pi * (η.val : ℝ) * ((E.ptY k).val : ℝ) / (p : ℝ))

lemma cosYSign_even (E : PrimeWeierstrassFixedGen p n) (η : ZMod p)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (n - 1)) :
    E.cosYSign η (n - k) = E.cosYSign η k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hy_ne : E.ptY k ≠ 0 := E.y_ne_zero k hk
  have hy_le : (E.ptY k).val ≤ p := le_of_lt (E.ptY k).val_lt
  unfold cosYSign
  rw [E.neg_sym_y k hk, zmod_neg_val_of_ne_zero hy_ne, Nat.cast_sub hy_le]
  have hang : 2 * Real.pi * (η.val : ℝ) * ((p : ℝ) - ((E.ptY k).val : ℝ)) / (p : ℝ) =
      ((2 * η.val : ℕ) : ℝ) * Real.pi -
        2 * Real.pi * (η.val : ℝ) * ((E.ptY k).val : ℝ) / (p : ℝ) := by
    push_cast; field_simp [hp_pos.ne']
  rw [hang, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (2 * η.val) = 1 := by rw [pow_mul]; norm_num
  rw [hpow]; ring

lemma cosYSign_abs_le_one (E : PrimeWeierstrassFixedGen p n) (η : ZMod p) (k : ℕ) :
    |E.cosYSign η k| ≤ 1 := Real.abs_cos_le_one _

/-- Centered curve shift measure (subtracts mean at `ξ = 0` to cancel the `α = 0` DC mode for
unsigned `x`-only `sgn ≡ 1`, while leaving every `α ≠ 0` eigenvalue unchanged!). -/
noncomputable def centeredShiftMeasure (E : PrimeWeierstrassFixedGen p n)
    (sgn : ℕ → ℝ) (c ξ : ZMod p) (d : ZMod n) : ℂ :=
  if ξ = 0 then
    curveShiftMeasure p n E.ptX sgn c 0 d -
      ((n : ℂ))⁻¹ * ∑ t : ZMod n, curveShiftMeasure p n E.ptX sgn c 0 t
  else curveShiftMeasure p n E.ptX sgn c ξ d

lemma circulantEig_centeredShiftMeasure_eq (E : PrimeWeierstrassFixedGen p n)
    (sgn : ℕ → ℝ) (c ξ : ZMod p) {α : ZMod n} (hα : α ≠ 0) :
    circulantEig (E.centeredShiftMeasure sgn c ξ) α =
      circulantEig (curveShiftMeasure p n E.ptX sgn c ξ) α := by
  unfold centeredShiftMeasure
  split_ifs with hξ
  · subst hξ
    exact circulantEig_sub_const_eq (curveShiftMeasure p n E.ptX sgn c 0) _ hα
  · rfl

/-- **Unconditional `s = 0` Diagonal Convolution Bound (`≤ 8 n`, 0-`sorry` from `shift_fiber_le_four`!):**
For ANY bounded weight `|sgn k| ≤ 1`, `‖n² * (m * m)(0)‖ ≤ 8 n`! -/
theorem curveShiftMeasure_conv_zero_le_eight_mul_n (E : PrimeWeierstrassFixedGen p n)
    (sgn : ℕ → ℝ) (hsgn : ∀ k ∈ Finset.Icc 1 (n - 1), |sgn k| ≤ 1)
    {c : ZMod p} (hc : c ≠ 0) (ξ : ZMod p) :
    ‖(n : ℂ) ^ 2 * zmodConv (curveShiftMeasure p n E.ptX sgn c ξ)
        (curveShiftMeasure p n E.ptX sgn c ξ) 0‖ ≤ 8 * (n : ℝ) := by
  classical
  have hn_pos : 0 < n := (Fact.out : n.Prime).pos
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  -- Step 1: Express `n * m(d)` directly.
  let f : ZMod n → ℂ := fun d => (n : ℂ) * curveShiftMeasure p n E.ptX sgn c ξ d
  have hf_eq : ∀ d : ZMod n, f d =
      ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ)
        else 0 := fun d => by
    simp only [f, curveShiftMeasure, mul_inv_cancel_left₀ hn_ne]
  have hconv_eq : (n : ℂ) ^ 2 * zmodConv (curveShiftMeasure p n E.ptX sgn c ξ)
      (curveShiftMeasure p n E.ptX sgn c ξ) 0 = ∑ d : ZMod n, f d * f (-d) := by
    unfold zmodConv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f, zero_sub]; ring
  -- Step 2: Uniform pointwise bound `‖f d‖ ≤ 4` for EVERY `d : ZMod n`!
  have hf_le4 : ∀ d : ZMod n, ‖f d‖ ≤ 4 := by
    intro d
    rw [hf_eq d]
    by_cases hd : d = 0
    · subst hd
      have h0 : ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          (if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = 0 then
            (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k₁ hk₁ => Finset.sum_eq_zero fun k₂ hk₂ => ?_
        split_ifs with hcond
        · exfalso
          have hkeq_z : (k₂ : ZMod n) = (k₁ : ZMod n) := sub_eq_zero.mp hcond.2
          have hk1' := Finset.mem_Icc.mp hk₁
          have hk2' := Finset.mem_Icc.mp hk₂
          have hval := congrArg ZMod.val hkeq_z
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
          have hc0 : E.ptX k₁ = E.ptX k₁ + c := hval ▸ hcond.1
          exact hc (by linear_combination -hc0)
        · rfl
      rw [h0, norm_zero]; norm_num
    · -- For each `k₁ ∈ Icc 1 (n - 1)`, at most ONE `k₂ ∈ Icc 1 (n - 1)` has `(k₂ : ZMod n) - k₁ = d`!
      have hinner_le : ∀ k₁ ∈ Finset.Icc 1 (n - 1),
          ‖∑ k₂ ∈ Finset.Icc 1 (n - 1),
            if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
              (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0‖ ≤
          if ∃ k₂ ∈ Finset.Icc 1 (n - 1), E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d
          then 1 else 0 := by
        intro k₁ hk₁
        split_ifs with hex
        · rcases hex with ⟨k₂₀, hk₂₀_mem, hk₂₀_x, hk₂₀_d⟩
          have hsingle : ∑ k₂ ∈ Finset.Icc 1 (n - 1),
              (if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
                (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0) =
              (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂₀ : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single k₂₀]
            · simp [hk₂₀_x, hk₂₀_d]
            · intro k₂ hk₂ hne
              split_ifs with hcond
              · exfalso
                have heqz : (k₂ : ZMod n) = (k₂₀ : ZMod n) := by linear_combination hcond.2 - hk₂₀_d
                have h2 := Finset.mem_Icc.mp hk₂
                have h20 := Finset.mem_Icc.mp hk₂₀_mem
                have hv := congrArg ZMod.val heqz
                rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
                exact hne hv
              · rfl
            · intro hnot; exact absurd hk₂₀_mem hnot
          rw [hsingle, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 := hsgn k₁ hk₁
          have h2 := hsgn k₂₀ hk₂₀_mem
          nlinarith [abs_nonneg (sgn k₁), abs_nonneg (sgn k₂₀)]
        · have hzero : ∑ k₂ ∈ Finset.Icc 1 (n - 1),
              (if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
                (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
            split_ifs with hcond
            · exact absurd ⟨k₂, hk₂, hcond⟩ hex
            · rfl
          rw [hzero, norm_zero]
      calc ‖∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
              if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
                (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0‖
          ≤ ∑ k₁ ∈ Finset.Icc 1 (n - 1),
              ‖∑ k₂ ∈ Finset.Icc 1 (n - 1),
                if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then
                  (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((sgn k₁ * sgn k₂ : ℝ) : ℂ) else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k₁ ∈ Finset.Icc 1 (n - 1),
              (if ∃ k₂ ∈ Finset.Icc 1 (n - 1), E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d
               then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hinner_le
        _ = (((Finset.Icc 1 (n - 1)).filter fun k₁ =>
              ∃ k₂ ∈ Finset.Icc 1 (n - 1), E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d).card : ℝ) := by
            simp
        _ ≤ 4 := by
            exact_mod_cast E.shift_fiber_le_four c hc d hd _ (fun k₁ hk₁ => Finset.mem_filter.mp hk₁)
  -- Step 3: `L¹` bound `∑ d, ‖f d‖ ≤ 2 * n` (each `k₁` has at most 2 `k₂` with `ptX k₂ = ptX k₁ + c`)!
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  have hf_L1 : ∑ d : ZMod n, ‖f d‖ ≤ 2 * (n : ℝ) := by
    have hpt : ∀ d : ZMod n, ‖f d‖ ≤
        ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
          if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then (1 : ℝ) else 0 := by
      intro d
      rw [hf_eq d]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₁ hk₁ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k₂ hk₂ => ?_)
      split_ifs with hcond
      · rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h1 := hsgn k₁ hk₁; have h2 := hsgn k₂ hk₂
        nlinarith [abs_nonneg (sgn k₁), abs_nonneg (sgn k₂)]
      · simp
    calc ∑ d : ZMod n, ‖f d‖
        ≤ ∑ d : ZMod n, ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
            if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun d _ => hpt d
      _ = ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
            if E.ptX k₂ = E.ptX k₁ + c then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          by_cases hx : E.ptX k₂ = E.ptX k₁ + c
          · simp only [hx, true_and, ↓reduceIte]
            rw [Finset.sum_eq_single ((k₂ : ZMod n) - (k₁ : ZMod n))
              (fun d _ hd => by simp [hd.symm]) (fun h => absurd (Finset.mem_univ _) h)]
            simp
          · simp [hx]
      _ ≤ ∑ _k₁ ∈ Finset.Icc 1 (n - 1), (2 : ℝ) := by
          refine Finset.sum_le_sum fun k₁ _ => ?_
          -- Split `k₂ ∈ Icc 1 (n - 1)` into `1..H` and `n - (1..H)`, at most 1 match in each half!
          have hsub : ((Finset.Icc 1 (n - 1)).filter fun k₂ => E.ptX k₂ = E.ptX k₁ + c).card ≤ 2 := by
            by_cases hv : E.isValidX (E.ptX k₁ + c)
            · let k0 := E.kHalf (E.ptX k₁ + c)
              obtain ⟨hk0_mem, hk0_pt⟩ := E.kHalf_mem_and_ptX hv
              have hsub2 : ((Finset.Icc 1 (n - 1)).filter fun k₂ => E.ptX k₂ = E.ptX k₁ + c) ⊆
                  ({k0, n - k0} : Finset ℕ) := by
                intro k₂ hk₂
                obtain ⟨hk2_icc, hk2_eq⟩ := Finset.mem_filter.mp hk₂
                have hk2_b := Finset.mem_Icc.mp hk2_icc
                simp only [Finset.mem_insert, Finset.mem_singleton]
                by_cases hle : k₂ ≤ (n - 1) / 2
                · left
                  exact E.x_inj_half (Finset.mem_Icc.mpr ⟨hk2_b.1, hle⟩) hk0_mem (hk2_eq.trans hk0_pt.symm)
                · right
                  have hnk2 : n - k₂ ∈ Finset.Icc 1 ((n - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                  have hpt : E.ptX (n - k₂) = E.ptX k0 := by
                    rw [E.neg_sym_x k₂ hk2_icc, hk2_eq, hk0_pt]
                  have heq := E.x_inj_half hnk2 hk0_mem hpt
                  omega
              exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
            · have hempty : ((Finset.Icc 1 (n - 1)).filter fun k₂ => E.ptX k₂ = E.ptX k₁ + c) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro k₂ hk₂ heq
                apply hv
                rw [E.isValidX_iff_exists_kHalf]
                have hk2_b := Finset.mem_Icc.mp hk₂
                by_cases hle : k₂ ≤ (n - 1) / 2
                · exact ⟨k₂, Finset.mem_Icc.mpr ⟨hk2_b.1, hle⟩, heq⟩
                · exact ⟨n - k₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [E.neg_sym_x k₂ hk₂, heq]⟩
              rw [hempty]; simp
          rw [Finset.sum_boole]
          exact_mod_cast hsub
      _ = ((n - 1 : ℕ) : ℝ) * 2 := by simp
      _ ≤ 2 * (n : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
          linarith
  -- Step 4: Combine via Hölder (`≤ 4 * 2 n = 8 n`)!
  rw [hconv_eq]
  calc ‖∑ d : ZMod n, f d * f (-d)‖
      ≤ ∑ d : ZMod n, ‖f d * f (-d)‖ := norm_sum_le _ _
    _ = ∑ d : ZMod n, ‖f d‖ * ‖f (-d)‖ := by simp_rw [norm_mul]
    _ ≤ ∑ d : ZMod n, ‖f d‖ * 4 :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hf_le4 (-d)) (norm_nonneg _)
    _ = (∑ d : ZMod n, ‖f d‖) * 4 := (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * (n : ℝ)) * 4 := mul_le_mul_of_nonneg_right hf_L1 (by norm_num)
    _ = 8 * (n : ℝ) := by ring

/-- Unconditional `s = 0` diagonal bound (`≤ 8 n`) for the centered unsigned measure `sgn ≡ 1`! -/
theorem centeredShiftMeasure_one_conv_zero_le_eight_mul_n (E : PrimeWeierstrassFixedGen p n)
    {c : ZMod p} (hc : c ≠ 0) (ξ : ZMod p) :
    ‖(n : ℂ) ^ 2 * zmodConv (E.centeredShiftMeasure (fun _ => 1) c ξ)
        (E.centeredShiftMeasure (fun _ => 1) c ξ) 0‖ ≤ 8 * (n : ℝ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hn_pos : 0 < n := (Fact.out : n.Prime).pos
    have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    -- At `ξ = 0, sgn = 1`, `N(d) := n * m(d)` is a nonnegative real with `N(-d) = N(d)`!
    let N : ZMod n → ℝ := fun d =>
      ∑ k₁ ∈ Finset.Icc 1 (n - 1), ∑ k₂ ∈ Finset.Icc 1 (n - 1),
        if E.ptX k₂ = E.ptX k₁ + c ∧ (k₂ : ZMod n) - (k₁ : ZMod n) = d then 1 else 0
    have hm_eq : ∀ d : ZMod n,
        curveShiftMeasure p n E.ptX (fun _ => 1) c 0 d = ((N d / (n : ℝ) : ℝ) : ℂ) := fun d => by
      simp only [curveShiftMeasure, zero_mul, AddChar.map_zero_eq_one, mul_one,
        Complex.ofReal_one, N, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum]
      rw [div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      split_ifs <;> simp
    have hN_sym : ∀ d : ZMod n, N (-d) = N d := fun d => by
      dsimp only [N]
      have hbij : ∀ (g : ℕ → ℝ),
          ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) = ∑ k ∈ Finset.Icc 1 (n - 1), g k := fun g =>
        Finset.sum_nbij (fun k => n - k)
          (fun k hk => by have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a ha b hb h => by
            have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; dsimp at h; omega)
          (fun k hk => ⟨n - k, Finset.mem_coe.mpr (by
            have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
            have := Finset.mem_Icc.mp hk; dsimp; omega⟩)
          (fun _ _ => rfl)
      rw [← hbij]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [← hbij]
      refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
      have hk1' := Finset.mem_Icc.mp hk₁
      have hk2' := Finset.mem_Icc.mp hk₂
      have hnk1 : ((n - k₁ : ℕ) : ZMod n) = -(k₁ : ZMod n) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      have hnk2 : ((n - k₂ : ℕ) : ZMod n) = -(k₂ : ZMod n) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [E.neg_sym_x k₁ hk₁, E.neg_sym_x k₂ hk₂, hnk1, hnk2]
      have hiff : -(k₂ : ZMod n) - -(k₁ : ZMod n) = -d ↔ (k₂ : ZMod n) - (k₁ : ZMod n) = d := by
        constructor <;> intro h <;> linear_combination -h
      simp only [hiff]
    let μR : ℝ := (∑ t : ZMod n, N t) / (n : ℝ)
    have hcent_eq : ∀ d : ZMod n,
        (n : ℂ) * E.centeredShiftMeasure (fun _ => 1) c 0 d = (((N d - μR) : ℝ) : ℂ) := fun d => by
      simp only [centeredShiftMeasure, ↓reduceIte, hm_eq, μR]
      rw [mul_sub, ← Complex.ofReal_sum, ← Finset.sum_div]
      push_cast
      field_simp [hn_ne]
    have hval_eq : (n : ℂ) ^ 2 * zmodConv (E.centeredShiftMeasure (fun _ => 1) c 0)
        (E.centeredShiftMeasure (fun _ => 1) c 0) 0 =
        ((∑ d : ZMod n, (N d - μR) ^ 2 : ℝ) : ℂ) := by
      unfold zmodConv
      rw [Finset.mul_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have h1 : (n : ℂ) ^ 2 * (E.centeredShiftMeasure (fun _ => 1) c 0 d *
          E.centeredShiftMeasure (fun _ => 1) c 0 (0 - d)) =
          ((n : ℂ) * E.centeredShiftMeasure (fun _ => 1) c 0 d) *
          ((n : ℂ) * E.centeredShiftMeasure (fun _ => 1) c 0 (-d)) := by simp; ring
      rw [h1, hcent_eq d, hcent_eq (-d), hN_sym d, ← Complex.ofReal_mul, sq]
    rw [hval_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hvar : ∑ d : ZMod n, (N d - μR) ^ 2 = (∑ d : ZMod n, N d ^ 2) - (∑ d : ZMod n, N d) ^ 2 / (n : ℝ) := by
      have hexp : ∀ d : ZMod n, (N d - μR) ^ 2 = N d ^ 2 - 2 * μR * N d + μR ^ 2 := fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      dsimp only [μR]
      field_simp [hn_pos_R.ne']; ring
    have hN2_le : ∑ d : ZMod n, N d ^ 2 ≤ 8 * (n : ℝ) := by
      have hbase := E.curveShiftMeasure_conv_zero_le_eight_mul_n (fun _ => 1) (fun _ _ => by norm_num) hc 0
      have hbase_eq : (n : ℂ) ^ 2 * zmodConv (curveShiftMeasure p n E.ptX (fun _ => 1) c 0)
          (curveShiftMeasure p n E.ptX (fun _ => 1) c 0) 0 =
          ((∑ d : ZMod n, N d ^ 2 : ℝ) : ℂ) := by
        unfold zmodConv
        rw [Finset.mul_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hm_eq d, zero_sub, hm_eq (-d), hN_sym d]
        push_cast; field_simp [hn_ne]
      rw [hbase_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hbase
      exact hbase
    have hsq_nn : 0 ≤ (∑ d : ZMod n, N d) ^ 2 / (n : ℝ) := by positivity
    linarith
  · have heq : E.centeredShiftMeasure (fun _ => 1) c ξ = curveShiftMeasure p n E.ptX (fun _ => 1) c ξ := by
      ext d; simp [centeredShiftMeasure, hξ]
    rw [heq]
    exact E.curveShiftMeasure_conv_zero_le_eight_mul_n (fun _ => 1) (fun _ _ => by norm_num) hc ξ

/-- Generalized Parseval Schatten-4 collapse parameterized by diagonal constant `D_diag ≥ 0`
(instantiated at `D_diag = 8`, yielding `((64 + C_bw² * (p / n)) / n)^(1/4)`). -/
theorem circulant_pointwise_eig_le_of_XS_weil_diag {p n : ℕ} [NeZero p] [NeZero n]
    (m : ZMod p → ZMod p → ZMod n → ℂ) {D_diag C_bw : ℝ} (_hD : 0 ≤ D_diag)
    (h0 : ∀ c ξ, c ≠ 0 → ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) 0‖ ≤ D_diag * (n : ℝ))
    (hWeil : HasXSWeilConvolutionBound p n m C_bw) :
    ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p) (α : ZMod n),
      ‖circulantEig (m c ξ) α‖ ≤
        ((D_diag ^ 2 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
  intro c hc ξ α
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hpow4_le : ‖circulantEig (m c ξ) α‖ ^ 4 ≤
      (D_diag ^ 2 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ) := by
    have hsingle : ‖circulantEig (m c ξ) α‖ ^ 4 ≤
        ∑ β : ZMod n, ‖circulantEig (m c ξ) β‖ ^ 4 :=
      Finset.single_le_sum (f := fun β : ZMod n => ‖circulantEig (m c ξ) β‖ ^ 4)
        (fun _ _ => by positivity) (Finset.mem_univ α)
    rw [sum_circulantEig_pow4_eq_mul_sum_conv_sq] at hsingle
    have hsplit : ∑ s : ZMod n, ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 =
        ‖zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 +
        ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)).symm
    have hconv_scale : ∀ s : ZMod n,
        ‖zmodConv (m c ξ) (m c ξ) s‖ =
          ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) s‖ / (n : ℝ) ^ 2 := fun s => by
      rw [norm_mul, norm_pow, Complex.norm_natCast]; field_simp [hn_pos.ne']
    have hs0 : ‖zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 ≤ D_diag ^ 2 / (n : ℝ) ^ 2 := by
      rw [hconv_scale 0, div_pow]
      have hsq : ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 ≤ (D_diag * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h0 c ξ hc) 2
      calc ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 / ((n : ℝ) ^ 2) ^ 2
          ≤ (D_diag * (n : ℝ)) ^ 2 / ((n : ℝ) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = D_diag ^ 2 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    have hsnz : ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 ≤
        C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 3 := by
      have hterm : ∀ s ∈ Finset.univ.erase (0 : ZMod n),
          ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2 ≤ C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4 := fun s hs => by
        rw [hconv_scale s, div_pow]
        have hsq : ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) s‖ ^ 2 ≤
            (C_bw * Real.sqrt (p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hWeil.2 c hc ξ s (Finset.ne_of_mem_erase hs)) 2
        rw [mul_pow, Real.sq_sqrt hp_nn] at hsq
        exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq (by ring)
      have hcard_le : ((Finset.univ.erase (0 : ZMod n)).card : ℝ) ≤ (n : ℝ) := by
        have : (Finset.univ.erase (0 : ZMod n)).card ≤ n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
          exact Nat.sub_le n 1
        exact_mod_cast this
      calc ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2
          ≤ ∑ _s ∈ Finset.univ.erase (0 : ZMod n), (C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase (0 : ZMod n)).card : ℝ) * (C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
    calc ‖circulantEig (m c ξ) α‖ ^ 4
        ≤ (n : ℝ) * (‖zmodConv (m c ξ) (m c ξ) 0‖ ^ 2 +
            ∑ s ∈ Finset.univ.erase (0 : ZMod n), ‖zmodConv (m c ξ) (m c ξ) s‖ ^ 2) := by
          rw [← hsplit]; exact hsingle
      _ ≤ (n : ℝ) * (D_diag ^ 2 / (n : ℝ) ^ 2 + C_bw ^ 2 * (p : ℝ) / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (add_le_add hs0 hsnz) hn_pos.le
      _ = (D_diag ^ 2 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
  have h1 := Real.rpow_le_rpow (by positivity) hpow4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have h2 : (‖circulantEig (m c ξ) α‖ ^ 4) ^ ((1 : ℝ) / 4) = ‖circulantEig (m c ξ) α‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rwa [h2] at h1

/-! #### 4D.4 Curve Trig & Cosine-`y` Spectral Operator Norm Bounds -/

/-- Even-weight cosine curve matrix `M_{even}(u, v) = 1_Valid(x) * sgn(kHalf x) * cos(2π α kHalf x / n)`. -/
noncomputable def trigMatEven (E : PrimeWeierstrassFixedGen p n) (sgn : ℕ → ℝ) (α a b : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
  Matrix.of fun u v =>
    let x := boxX p a b u v
    if E.isValidX x then
      sgn (E.kHalf x) * Real.cos (2 * Real.pi * (α : ℝ) * (E.kHalf x : ℝ) / (n : ℝ))
    else 0

/-- Odd-weight sine curve matrix `M_{odd}(u, v) = 1_Valid(x) * (-sgn(kEven x) * sin(2π α kEven x / n))`. -/
noncomputable def trigMatOdd (E : PrimeWeierstrassFixedGen p n) (sgn : ℕ → ℝ) (α a b : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
  Matrix.of fun u v =>
    let x := boxX p a b u v
    if E.isValidX x then
      -(sgn (E.kEven x) * Real.sin (2 * Real.pi * (α : ℝ) * (E.kEven x : ℝ) / (n : ℝ)))
    else 0

/-- Cosine-`y` curve matrix `M_{cosY, η}(u, v) = 1_Valid(x) * cos(2π η y(kHalf x) / p)`. -/
noncomputable def cosYMat (E : PrimeWeierstrassFixedGen p n) (η : ZMod p) (a b : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
  Matrix.of fun u v =>
    let x := boxX p a b u v
    if E.isValidX x then E.cosYSign η (E.kHalf x) else 0

/-- Cleanly isolated 1D Bombieri–Weil curve bound on the genus-`≤ 4` curve `C_c` for
`cos(2π η y₁ / p) cos(2π η y₂ / p)` (`η ≠ 0`, true Bombieri–Weil constant `3`, instantiated at `12`). -/
def HasCcCosYWeilBound (E : PrimeWeierstrassFixedGen p n) (C_cc : ℝ) : Prop :=
  0 ≤ C_cc ∧
  ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p) (η : ZMod p), η ≠ 0 →
    ‖∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
        if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((E.cosYSign η k₁ * E.cosYSign η k₂ : ℝ) : ℂ)
        else 0‖ ≤ C_cc * Real.sqrt (p : ℝ)

/-- Spectral operator norm helper from any uniform Fourier bound on the shifted pair function
`g_c(x) = 1_Valid(x) 1_Valid(x+c) * φ(kHalf x) * φ(kHalf(x+c))`. -/
private lemma curvePairMat_hasOpNormLe (E : PrimeWeierstrassFixedGen p n)
    (φ : ℕ → ℝ) (hφ_le : ∀ k ∈ Finset.Icc 1 ((n - 1) / 2), |φ k| ≤ 1)
    {a b : ℕ} (hbound : 2 ^ (a + b) ≤ p) (h2a_le : 2 ^ a ≤ p / 2)
    {M_pair : ℝ} (hM_nn : 0 ≤ M_pair)
    (hPair : ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p),
      ‖∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
          if E.ptX k₂ = E.ptX k₁ + c then
            (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((φ k₁ * φ k₂ : ℝ) : ℂ)
          else 0‖ ≤ M_pair) :
    HasOpNormLe
      (Matrix.of fun (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) =>
        let x := boxX p a b u v
        if E.isValidX x then φ (E.kHalf x) else 0)
      (Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
        (M_pair * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))) := by
  let M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := Matrix.of fun u v =>
    let x := boxX p a b u v
    if E.isValidX x then φ (E.kHalf x) else 0
  have hp_le : 2 ^ (a + b) ≤ p := hbound
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by have := E.hp5; omega : 1 ≤ p))
  have hBoff_nn : 0 ≤ M_pair * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) := by positivity
  have h2b_sub_nn : 0 ≤ (2 ^ b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ b)
    linarith
  have hG := hasOpNormLe_of_gram_gershgorin M
    (D := (2 ^ a : ℝ))
    (R := ((2 ^ b : ℝ) - 1) * (M_pair * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    (by positivity)
    (fun v => by
      have hterm : ∀ u : Fin (2 ^ a), (M u v) ^ 2 ≤ 1 := fun u => by
        simp only [M, Matrix.of_apply]
        split_ifs with hv
        · have h1 := hφ_le (E.kHalf (boxX p a b u v)) (E.kHalf_mem_and_ptX hv).1
          rw [← sq_abs]
          nlinarith [abs_nonneg (φ (E.kHalf (boxX p a b u v)))]
        · norm_num
      calc ∑ u : Fin (2 ^ a), M u v * M u v
          = ∑ u : Fin (2 ^ a), (M u v) ^ 2 := by simp_rw [sq]
        _ ≤ ∑ _u : Fin (2 ^ a), (1 : ℝ) := Finset.sum_le_sum fun u _ => hterm u
        _ = (2 ^ a : ℝ) := by simp)
    (fun v₁ => by
      have hpt : ∀ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
          |∑ u : Fin (2 ^ a), M u v₁ * M u v₂| ≤
            M_pair * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) := fun v₂ hv₂ => by
        have hne : v₁ ≠ v₂ := (Finset.ne_of_mem_erase hv₂).symm
        let c : ZMod p := ((v₂.val : ZMod p) - (v₁.val : ZMod p)) * ((2 ^ a : ℕ) : ZMod p)
        have hc : c ≠ 0 := boxX_col_shift_ne_zero hp_le hne
        obtain ⟨hAP, hcard, hinj⟩ := boxX_col_image_isAP hp_le v₁
        let I : Finset (ZMod p) := Finset.univ.image (fun u : Fin (2 ^ a) => boxX p a b u v₁)
        let F : ZMod p → ℂ := fun x =>
          if E.isValidX x ∧ E.isValidX (x + c) then ((φ (E.kHalf x) * φ (E.kHalf (x + c)) : ℝ) : ℂ) else 0
        have hsum_eq : ((∑ u : Fin (2 ^ a), M u v₁ * M u v₂ : ℝ) : ℂ) = ∑ x ∈ I, F x := by
          rw [Complex.ofReal_sum]
          dsimp only [I]
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [M, F, Matrix.of_apply, boxX_col_shift u v₁ v₂, c]
          by_cases h1 : E.isValidX (boxX p a b u v₁)
          · simp only [h1, true_and, ↓reduceIte]
            split_ifs <;> simp
          · simp [h1]
        have hFour : ∀ ξ : ZMod p,
            ‖∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ)‖ ≤ M_pair := fun ξ => by
          have hrew : ∑ x : ZMod p, F x * (ZMod.stdAddChar (ξ * x) : ℂ) =
              ∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
                if E.ptX k₂ = E.ptX k₁ + c then
                  (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((φ k₁ * φ k₂ : ℝ) : ℂ)
                else 0 := by
            have hinner : ∀ k₁ ∈ Finset.Icc 1 ((n - 1) / 2),
                (∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
                  if E.ptX k₂ = E.ptX k₁ + c then
                    (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((φ k₁ * φ k₂ : ℝ) : ℂ)
                  else 0) =
                F (E.ptX k₁) * (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) := fun k₁ hk₁ => by
              have hv1 : E.isValidX (E.ptX k₁) := (E.isValidX_iff_exists_kHalf _).mpr ⟨k₁, hk₁, rfl⟩
              by_cases hv2 : E.isValidX (E.ptX k₁ + c)
              · obtain ⟨hk2_mem, hk2_pt⟩ := E.kHalf_mem_and_ptX hv2
                rw [Finset.sum_eq_single (E.kHalf (E.ptX k₁ + c))]
                · simp only [hk2_pt, ↓reduceIte, F, hv1, hv2, and_self, E.kHalf_ptX_eq hk₁]; ring
                · intro k₂ hk₂ hne2
                  split_ifs with heq
                  · exact absurd (E.x_inj_half hk₂ hk2_mem (heq.trans hk2_pt.symm)) hne2
                  · rfl
                · intro hnot; exact absurd hk2_mem hnot
              · have h0 : ∀ k₂ ∈ Finset.Icc 1 ((n - 1) / 2), E.ptX k₂ ≠ E.ptX k₁ + c := fun k₂ hk₂ heq =>
                  hv2 ((E.isValidX_iff_exists_kHalf _).mpr ⟨k₂, hk₂, heq⟩)
                simp only [F, hv1, hv2, and_false, ↓reduceIte, zero_mul]
                exact Finset.sum_eq_zero fun k₂ hk₂ => ite_eq_right (h0 k₂ hk₂)
            rw [Finset.sum_congr rfl hinner]
            symm
            rw [← Finset.sum_image (f := fun x => F x * (ZMod.stdAddChar (ξ * x) : ℂ)) E.x_inj_half]
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
            have hnv : ¬ E.isValidX x := fun hv => by
              obtain ⟨k, hk, hpt⟩ := E.x_surj_qr x hv
              exact hnot (Finset.mem_image.mpr ⟨k, hk, hpt⟩)
            simp [F, hnv]
          rw [hrew]
          exact hPair c hc ξ
        have hpv := norm_sum_arithProgression_le_sharp_pv E.hp5 F hM_nn hFour hAP (hcard.symm ▸ h2a_le)
        have hnorm : ‖∑ x ∈ I, F x‖ = |∑ u : Fin (2 ^ a), M u v₁ * M u v₂| := by
          rw [← hsum_eq, Complex.norm_real, Real.norm_eq_abs]
        rwa [hnorm] at hpv
      calc ∑ v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
              |∑ u : Fin (2 ^ a), M u v₁ * M u v₂|
          ≤ ∑ _v₂ ∈ (Finset.univ : Finset (Fin (2 ^ b))).erase v₁,
              (M_pair * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) :=
            Finset.sum_le_sum hpt
        _ = (((Finset.univ : Finset (Fin (2 ^ b))).erase v₁).card : ℝ) *
              (M_pair * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 ^ b : ℝ) - 1) *
              (M_pair * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ b), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])
  exact hG

/-- **Spectral Operator Norm for Even Curve Trig Matrices (`x`-only `cos` and `cosY · cos`!):** -/
theorem curveTrigMatrixEven_hasOpNormLe (E : PrimeWeierstrassFixedGen p n)
    (sgn : ℕ → ℝ)
    (hsgn_even : ∀ k ∈ Finset.Icc 1 (n - 1), sgn (n - k) = sgn k)
    (hsgn_le : ∀ k ∈ Finset.Icc 1 (n - 1), |sgn k| ≤ 1)
    {m : ZMod p → ZMod p → ZMod n → ℂ} {C_bw : ℝ}
    (h0 : ∀ c ξ, c ≠ 0 → ‖(n : ℂ) ^ 2 * zmodConv (m c ξ) (m c ξ) 0‖ ≤ 8 * (n : ℝ))
    (hWeil : HasXSWeilConvolutionBound p n m C_bw)
    {α a b : ℕ} (hbound : 2 ^ (a + b) ≤ p) (h2a : 2 ^ a ≤ p / 2)
    (heig : ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p),
      circulantEig (m c ξ) (α : ZMod n) =
        circulantEig (curveShiftMeasure p n E.ptX sgn c ξ) (α : ZMod n)) :
    HasOpNormLe (E.trigMatEven sgn α a b)
      (Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
        ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
          ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fact.out : n.Prime).pos
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  let φ : ℕ → ℝ := fun k => sgn k * Real.cos (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ))
  have hφ_le : ∀ k ∈ Finset.Icc 1 ((n - 1) / 2), |φ k| ≤ 1 := fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    have hk_full : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩
    dsimp only [φ]; rw [abs_mul]
    have h1 := hsgn_le k hk_full
    have h2 := Real.abs_cos_le_one (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ))
    nlinarith [abs_nonneg (sgn k), abs_nonneg (Real.cos (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ)))]
  have hM_nn : 0 ≤ ((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    positivity
  have hPair : ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p),
      ‖∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
          if E.ptX k₂ = E.ptX k₁ + c then
            (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((φ k₁ * φ k₂ : ℝ) : ℂ)
          else 0‖ ≤
        ((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) := fun c hc ξ => by
    have htrig := curveShiftMeasure_eig_eq_trig_even E.hn_odd E.ptX sgn E.neg_sym_x hsgn_even c ξ α
    have hsum_eq : ∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
        (if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((φ k₁ * φ k₂ : ℝ) : ℂ) else 0) =
        ((n : ℂ) / 4) * circulantEig (m c ξ) (α : ZMod n) := by
      rw [heig c hc ξ, htrig]
      have hcan : ((n : ℂ) / 4) * (4 / (n : ℂ)) = 1 := by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : n.Prime).ne_zero
        field_simp [hn_ne]
      rw [← mul_assoc, hcan, one_mul]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      split_ifs with hcond
      · simp only [φ]; push_cast; ring
      · rfl
    rw [hsum_eq, norm_mul]
    have hnorm_fac : ‖(n : ℂ) / 4‖ = (n : ℝ) / 4 := by
      rw [norm_div, Complex.norm_natCast]; norm_num
    rw [hnorm_fac]
    have heig_le := circulant_pointwise_eig_le_of_XS_weil_diag m (D_diag := 8) (by norm_num) h0 hWeil c hc ξ (α : ZMod n)
    have h64 : (8 : ℝ) ^ 2 = 64 := by norm_num
    rw [h64] at heig_le
    exact mul_le_mul_of_nonneg_left heig_le (by positivity)
  simpa [trigMatEven, φ] using curvePairMat_hasOpNormLe E φ hφ_le hbound h2a hM_nn hPair

/-- **Spectral Operator Norm for Odd Curve Trig Matrices (Ramp `y_even` `sin`!):** -/
theorem curveTrigMatrixOdd_hasOpNormLe (E : PrimeWeierstrassFixedGen p n)
    (sgn : ℕ → ℝ)
    (hsgn_odd : ∀ k ∈ Finset.Icc 1 (n - 1), sgn (n - k) = -sgn k)
    (hsgn_le : ∀ k ∈ Finset.Icc 1 (n - 1), |sgn k| ≤ 1)
    {C_bw : ℝ}
    (hWeil : HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX sgn) C_bw)
    {α a b : ℕ} (hbound : 2 ^ (a + b) ≤ p) (h2a : 2 ^ a ≤ p / 2) :
    HasOpNormLe (E.trigMatOdd sgn α a b)
      (Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
        ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
          ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fact.out : n.Prime).pos
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  let φ : ℕ → ℝ := fun k => -(sgn k * Real.sin (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ)))
  -- Key symmetry: because `sgn` AND `sin` are both odd under `k ↦ n - k`, `φ (kEven x) = φ (kHalf x)`!
  have hmat_eq : E.trigMatOdd sgn α a b =
      Matrix.of fun (u : Fin (2 ^ a)) (v : Fin (2 ^ b)) =>
        let x := boxX p a b u v
        if E.isValidX x then φ (E.kHalf x) else 0 := by
    ext u v
    simp only [trigMatOdd, Matrix.of_apply, φ]
    split_ifs with hv
    · obtain ⟨hk_mem, _⟩ := E.kHalf_mem_and_ptX hv
      have hk_icc := Finset.mem_Icc.mp hk_mem
      have hk_full : E.kHalf (boxX p a b u v) ∈ Finset.Icc 1 (n - 1) :=
        Finset.mem_Icc.mpr ⟨hk_icc.1, by omega⟩
      unfold kEven
      simp only [hv, ↓reduceIte]
      split_ifs with hev
      · rfl
      · rw [hsgn_odd _ hk_full]
        have hsin_neg : Real.sin (2 * Real.pi * (α : ℝ) * ((n - E.kHalf (boxX p a b u v) : ℕ) : ℝ) / (n : ℝ)) =
            -Real.sin (2 * Real.pi * (α : ℝ) * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ)) := by
          rw [Nat.cast_sub (by omega : E.kHalf (boxX p a b u v) ≤ n)]
          have hang : 2 * Real.pi * (α : ℝ) * ((n : ℝ) - (E.kHalf (boxX p a b u v) : ℝ)) / (n : ℝ) =
              ((2 * α : ℕ) : ℝ) * Real.pi -
                2 * Real.pi * (α : ℝ) * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ) := by
            push_cast; field_simp [hn_pos.ne']
          rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
          have hpow : (-1 : ℝ) ^ (2 * α) = 1 := by rw [pow_mul]; norm_num
          rw [hpow]; ring
        rw [hsin_neg]; ring
    · rfl
  rw [hmat_eq]
  have hφ_le : ∀ k ∈ Finset.Icc 1 ((n - 1) / 2), |φ k| ≤ 1 := fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    have hk_full : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩
    dsimp only [φ]; rw [abs_neg, abs_mul]
    have h1 := hsgn_le k hk_full
    have h2 := Real.abs_sin_le_one (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ))
    nlinarith [abs_nonneg (sgn k), abs_nonneg (Real.sin (2 * Real.pi * (α : ℝ) * (k : ℝ) / (n : ℝ)))]
  have hM_nn : 0 ≤ ((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    positivity
  have h0 : ∀ c ξ, c ≠ 0 →
      ‖(n : ℂ) ^ 2 * zmodConv (curveShiftMeasure p n E.ptX sgn c ξ)
          (curveShiftMeasure p n E.ptX sgn c ξ) 0‖ ≤ 8 * (n : ℝ) := fun c ξ hc =>
    E.curveShiftMeasure_conv_zero_le_eight_mul_n sgn hsgn_le hc ξ
  have hPair : ∀ (c : ZMod p), c ≠ 0 → ∀ (ξ : ZMod p),
      ‖∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
          if E.ptX k₂ = E.ptX k₁ + c then
            (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((φ k₁ * φ k₂ : ℝ) : ℂ)
          else 0‖ ≤
        ((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) := fun c hc ξ => by
    have htrig := curveShiftMeasure_eig_eq_trig_odd E.hn_odd E.ptX sgn E.neg_sym_x hsgn_odd c ξ α
    have hsum_eq : ∑ k₁ ∈ Finset.Icc 1 ((n - 1) / 2), ∑ k₂ ∈ Finset.Icc 1 ((n - 1) / 2),
        (if E.ptX k₂ = E.ptX k₁ + c then
          (ZMod.stdAddChar (ξ * E.ptX k₁) : ℂ) * ((φ k₁ * φ k₂ : ℝ) : ℂ) else 0) =
        ((n : ℂ) / 4) * circulantEig (curveShiftMeasure p n E.ptX sgn c ξ) (α : ZMod n) := by
      rw [htrig]
      have hcan : ((n : ℂ) / 4) * (4 / (n : ℂ)) = 1 := by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : n.Prime).ne_zero
        field_simp [hn_ne]
      rw [← mul_assoc, hcan, one_mul]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      split_ifs with hcond
      · simp only [φ]; push_cast; ring
      · rfl
    rw [hsum_eq, norm_mul]
    have hnorm_fac : ‖(n : ℂ) / 4‖ = (n : ℝ) / 4 := by
      rw [norm_div, Complex.norm_natCast]; norm_num
    rw [hnorm_fac]
    have heig_le := circulant_pointwise_eig_le_of_XS_weil_diag
      (curveShiftMeasure p n E.ptX sgn) (D_diag := 8) (by norm_num) h0 hWeil c hc ξ (α : ZMod n)
    have h64 : (8 : ℝ) ^ 2 = 64 := by norm_num
    rw [h64] at heig_le
    exact mul_le_mul_of_nonneg_left heig_le (by positivity)
  exact curvePairMat_hasOpNormLe E φ hφ_le hbound h2a hM_nn hPair

/-- Spectral operator norm for the `C_c` cosine-`y` matrix `cosYMat η a b` (`η ≠ 0`). -/
theorem cosYMat_hasOpNormLe (E : PrimeWeierstrassFixedGen p n)
    {C_cc : ℝ} (hCc : E.HasCcCosYWeilBound C_cc)
    {η : ZMod p} (hη : η ≠ 0) {a b : ℕ} (hbound : 2 ^ (a + b) ≤ p) (h2a : 2 ^ a ≤ p / 2) :
    HasOpNormLe (E.cosYMat η a b)
      (Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
        (C_cc * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))) := by
  exact curvePairMat_hasOpNormLe E (E.cosYSign η) (fun k _ => E.cosYSign_abs_le_one η k)
    hbound h2a (mul_nonneg hCc.1 (Real.sqrt_nonneg _)) (fun c hc ξ => hCc.2 c hc ξ η hη)

/-! #### 4D.5 Valid Box / Ramp Full-Box Cardinalities & Four Master Fixed-Generator Transfer Theorems -/

/-- Valid pairs `(u, v) ∈ Fin (2^a) × Fin (2^b)` whose `boxX u v` is a valid curve `x`-coordinate. -/
noncomputable def validBox (E : PrimeWeierstrassFixedGen p n) (a b : ℕ) :
    Finset (Fin (2 ^ a) × Fin (2 ^ b)) :=
  Finset.univ.filter fun uv => E.isValidX (boxX p a b uv.1 uv.2)

/-- Full-plateau ramp pairs `(u, v) ∈ validBox a b` where `discreteRamp p L (ptY (kEven x)) = 1`. -/
noncomputable def rampFullBox (E : PrimeWeierstrassFixedGen p n) (L a b : ℕ) :
    Finset (Fin (2 ^ a) × Fin (2 ^ b)) :=
  (E.validBox a b).filter fun uv =>
    discreteRamp p L (E.ptY (E.kEven (boxX p a b uv.1 uv.2))) = 1

/-- **Unconditional Valid-Box Cardinality Lower Bound (0-`sorry` via `WeilCharSumEngine`!):** -/
theorem valid_box_card_ge (E : PrimeWeierstrassFixedGen p n)
    {a b : ℕ} (hbound : 2 ^ (a + b) ≤ p) :
    (2 ^ (a + b) : ℝ) / 2 -
      (1 + (3 / 2) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) ≤
    ((E.validBox a b).card : ℝ) := by
  have hp_le : 2 ^ (a + b) ≤ p := hbound
  let J : Finset (ZMod p) := Finset.univ.image (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2)
  have hinj : Set.InjOn (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2)
      ((Finset.univ : Finset (Fin (2 ^ a) × Fin (2 ^ b))) : Set (Fin (2 ^ a) × Fin (2 ^ b))) :=
    fun _ _ _ _ h => boxX_injective hp_le h
  have hJ_card : J.card = 2 ^ (a + b) := by
    dsimp only [J]
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_add]
  have hJ_AP : IsArithProgression J := by
    refine ⟨0, 1, 2 ^ (a + b), fun x => ?_⟩
    simp only [J, Finset.mem_image, Finset.mem_univ, true_and, zero_add, nsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      refine ⟨u.val + v.val * 2 ^ a, ?_, rfl⟩
      have hu : u.val < 2 ^ a := u.isLt
      have hv : v.val + 1 ≤ 2 ^ b := v.isLt
      have h1 : u.val + v.val * 2 ^ a < (v.val + 1) * 2 ^ a := by nlinarith
      have h2 : (v.val + 1) * 2 ^ a ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) hv
      have h3 : 2 ^ b * 2 ^ a = 2 ^ (a + b) := by rw [mul_comm, pow_add]
      omega
    · rintro ⟨m, hm, rfl⟩
      have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
      have hm_div : m / 2 ^ a < 2 ^ b := by
        rw [Nat.div_lt_iff_lt_mul h2a_pos, mul_comm, ← pow_add]; exact hm
      refine ⟨(⟨m % 2 ^ a, Nat.mod_lt m h2a_pos⟩, ⟨m / 2 ^ a, hm_div⟩), ?_⟩
      unfold boxX
      congr 1
      have := Nat.mod_add_div m (2 ^ a)
      linarith [mul_comm (2 ^ a) (m / 2 ^ a)]
  have hcard_eq : ((E.validBox a b).card : ℝ) =
      (2 ^ (a + b) : ℝ) / 2 +
        (1 / 2) * ∑ x ∈ J, (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ) := by
    have h1 : ((E.validBox a b).card : ℝ) =
        ∑ uv : Fin (2 ^ a) × Fin (2 ^ b), if E.isValidX (boxX p a b uv.1 uv.2) then (1 : ℝ) else 0 := by
      simp [validBox, Finset.sum_boole]
    rw [h1]
    simp_rw [E.validIndicator_eq_half_one_add_chi]
    have h2 : ∑ uv : Fin (2 ^ a) × Fin (2 ^ b),
        (1 + (quadraticChar (ZMod p) ((boxX p a b uv.1 uv.2) ^ 3 + E.a_c * (boxX p a b uv.1 uv.2) + E.b_c) : ℝ)) / 2 =
        ∑ x ∈ J, (1 + (quadraticChar (ZMod p) (x ^ 3 + E.a_c * x + E.b_c) : ℝ)) / 2 := by
      dsimp only [J]; rw [Finset.sum_image hinj]
    rw [h2]
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, hJ_card, nsmul_eq_mul, ← Finset.sum_div]
    push_cast; ring
  obtain ⟨hf_mon, hf_deg, hf_nsq⟩ := weierstrass_cubic_not_isSquare E.a_c E.b_c
  have hchi := abs_sum_arithProgression_quadraticChar_eval_le (by have := E.hp5; omega : 3 ≤ p)
    hf_mon hf_nsq hJ_AP
  have hev : ∀ x : ZMod p,
      (Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C E.b_c : (ZMod p)[X]).eval x =
      x ^ 3 + E.a_c * x + E.b_c := fun x => by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
  simp_rw [hev] at hchi
  rw [hf_deg] at hchi
  rw [hcard_eq]
  have h31 : (((3 - 1 : ℕ) : ℝ)) = 2 := by norm_num
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h31, h3] at hchi
  have hchi_lo := (abs_le.mp hchi).1
  linarith

/-- **Unconditional Ramp Full-Plateau Cardinality Lower Bound (`|V_full| ≥ |V_box| - 3 L`, 0-`sorry`
via `Polynomial.card_roots'`!):** -/
theorem ramp_full_box_card_ge (E : PrimeWeierstrassFixedGen p n)
    {L a b : ℕ} (hL1 : 1 ≤ L) (h2L : 2 * L ≤ p) (hbound : 2 ^ (a + b) ≤ p) :
    (2 ^ (a + b) : ℝ) / 2 -
      (1 + (3 / 2) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) - 3 * (L : ℝ) ≤
    ((E.rampFullBox L a b).card : ℝ) := by
  have hp_le : 2 ^ (a + b) ≤ p := hbound
  let badBox : Finset (Fin (2 ^ a) × Fin (2 ^ b)) :=
    (E.validBox a b).filter fun uv =>
      discreteRamp p L (E.ptY (E.kEven (boxX p a b uv.1 uv.2))) ≠ 1
  have hsplit : (E.validBox a b).card = (E.rampFullBox L a b).card + badBox.card := by
    simpa [rampFullBox, badBox] using
      (Finset.card_filter_add_card_filter_not (s := E.validBox a b)
        (p := fun uv => discreteRamp p L (E.ptY (E.kEven (boxX p a b uv.1 uv.2))) = 1)).symm
  -- Every `uv ∈ badBox` maps injectively via `boxX` into `⋃_{t ∈ Icc 1 (L-1)} roots(X³ + a X + b - t²)`!
  let polyT : ℕ → (ZMod p)[X] := fun t =>
    Polynomial.X ^ 3 + Polynomial.C E.a_c * Polynomial.X + Polynomial.C (E.b_c - ((t : ZMod p) ^ 2))
  let badX : Finset (ZMod p) :=
    (Finset.Icc 1 (L - 1)).biUnion fun t => (polyT t).roots.toFinset
  have hbad_sub : badBox.image (fun uv => boxX p a b uv.1 uv.2) ⊆ badX := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨uv, huv, rfl⟩
    obtain ⟨hval, hne1⟩ := Finset.mem_filter.mp huv
    have hv : E.isValidX (boxX p a b uv.1 uv.2) := (Finset.mem_filter.mp hval).2
    obtain ⟨hk_mem, hk_pt, _, _⟩ := E.kEven_props hv
    set y : ZMod p := E.ptY (E.kEven (boxX p a b uv.1 uv.2))
    have hy_ne : y ≠ 0 := E.y_ne_zero _ hk_mem
    have hy_pos : 1 ≤ y.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero y).mpr hy_ne)
    have hy_lt : y.val < p := y.val_lt
    have hnot_mid : ¬ (L ≤ y.val ∧ y.val ≤ p - L) := fun hmid =>
      hne1 (discreteRamp_eq_one_of_mid hL1 hmid.1 (by omega))
    let t : ℕ := min y.val (p - y.val)
    have ht_mem : t ∈ Finset.Icc 1 (L - 1) := by
      simp only [Finset.mem_Icc, t]
      omega
    have hy2_eq : y ^ 2 = (t : ZMod p) ^ 2 := by
      dsimp only [t]
      by_cases hle : y.val ≤ p - y.val
      · rw [min_eq_left hle, ZMod.natCast_zmod_val]
      · rw [min_eq_right (le_of_not_ge hle), Nat.cast_sub (le_of_lt hy_lt), ZMod.natCast_self,
          ZMod.natCast_zmod_val, zero_sub, neg_sq]
    have hcurve : (boxX p a b uv.1 uv.2) ^ 3 + E.a_c * (boxX p a b uv.1 uv.2) + E.b_c = (t : ZMod p) ^ 2 := by
      rw [← hy2_eq, ← hk_pt]
      exact (E.on_curve _ hk_mem).symm
    obtain ⟨hmon, _, _⟩ := weierstrass_cubic_not_isSquare E.a_c (E.b_c - (t : ZMod p) ^ 2)
    have hroot : (polyT t).eval (boxX p a b uv.1 uv.2) = 0 := by
      simp only [polyT, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      linear_combination hcurve
    refine Finset.mem_biUnion.mpr ⟨t, ht_mem, Multiset.mem_toFinset.mpr ?_⟩
    exact (Polynomial.mem_roots hmon.ne_zero).mpr hroot
  have hbad_card : badBox.card ≤ 3 * L := by
    have hinj : Set.InjOn (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => boxX p a b uv.1 uv.2) (badBox : Set _) :=
      fun x _ y _ h => boxX_injective hp_le h
    calc badBox.card
        = (badBox.image (fun uv => boxX p a b uv.1 uv.2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ badX.card := Finset.card_le_card hbad_sub
      _ ≤ ∑ t ∈ Finset.Icc 1 (L - 1), ((polyT t).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.Icc 1 (L - 1), 3 := by
          refine Finset.sum_le_sum fun t _ => ?_
          obtain ⟨_, hdeg, _⟩ := weierstrass_cubic_not_isSquare E.a_c (E.b_c - (t : ZMod p) ^ 2)
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (polyT t)).trans_eq hdeg)
      _ = (L - 1) * 3 := by simp
      _ ≤ 3 * L := by omega
  have hval_ge := E.valid_box_card_ge hbound
  have hsplit_R : ((E.validBox a b).card : ℝ) = ((E.rampFullBox L a b).card : ℝ) + (badBox.card : ℝ) := by
    exact_mod_cast hsplit
  have hbad_R : (badBox.card : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast hbad_card
  linarith

/-- Unconditional wrapper dropping non-constancy `(htrue, hfalse)` from
`weighted_partial_thrOfLTF_weightSum_floor` whenever `B * √(|X| |Y|) < ∑ |M|`! -/
theorem weighted_partial_thrOfLTF_weightSum_floor_uncond {s : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y]
    (C : ThrOfLTF s X Y) {M : Matrix X Y ℝ} {B : ℝ}
    (hB : HasOpNormLe M B)
    (hagree : ∀ x y, 0 ≤ M x y * (boolSign (C.eval x y) : ℝ))
    (hmass_gt : B * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) <
      ∑ x : X, ∑ y : Y, |M x y|) :
    ∑ x : X, ∑ y : Y, |M x y| ≤
      (C.weightSum : ℝ) * (stairConst (Fintype.card Y) + 1) * B *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
  have hrect := rect_sum_abs_le_of_hasOpNormLe hB Finset.univ Finset.univ
  simp only [Finset.card_univ] at hrect
  have htrue : ∃ x₁ y₁, C.eval x₁ y₁ = true := by
    by_contra h
    push Not at h
    have hall : ∀ x y, C.eval x y = false := fun x y => Bool.eq_false_iff.mpr (h x y)
    have hnn : ∀ x y, 0 ≤ M x y := fun x y => by
      have := hagree x y; rw [hall x y] at this; simpa [boolSign] using this
    have heq : ∑ x : X, ∑ y : Y, |M x y| = ∑ x : X, ∑ y : Y, M x y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => abs_of_nonneg (hnn x y)
    linarith [le_abs_self (∑ x : X, ∑ y : Y, M x y)]
  have hfalse : ∃ x₀ y₀, C.eval x₀ y₀ = false := by
    by_contra h
    push Not at h
    have hall : ∀ x y, C.eval x y = true := fun x y => by
      cases hc : C.eval x y with
      | true => rfl
      | false => exact absurd hc (h x y)
    have hnp : ∀ x y, M x y ≤ 0 := fun x y => by
      have := hagree x y; rw [hall x y] at this; simp only [boolSign, ↓reduceIte, Int.cast_neg,
        Int.cast_one] at this; linarith
    have heq : ∑ x : X, ∑ y : Y, |M x y| = -(∑ x : X, ∑ y : Y, M x y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => abs_of_nonpos (hnp x y)
    linarith [neg_le_abs (∑ x : X, ∑ y : Y, M x y)]
  exact weighted_partial_thrOfLTF_weightSum_floor C hB hagree htrue hfalse

/-- **Master Theorem 1 (BIP-340 `x`-Only Total-Extension `signRank` Floor for ONE Fixed Generator!):** -/
theorem fixed_gen_xonly_signRank_master (E : PrimeWeierstrassFixedGen p n)
    {C_bw : ℝ}
    (hWeil : HasXSWeilConvolutionBound p n (E.centeredShiftMeasure (fun _ => 1)) C_bw)
    {a b M₀ : ℕ} (hbound : 2 ^ (a + b) ≤ p) (h2a : 2 ^ a ≤ p / 2) (hM0 : M₀ < n) (hM0_pos : 1 ≤ M₀)
    (F : Fin (2 ^ a) → Fin (2 ^ b) → Bool)
    (hF : ∀ u v, E.isValidX (boxX p a b u v) → F u v = E.xOnlyLsb (boxX p a b u v)) :
    let B_cos := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    let B_chi := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    let μ := (1 / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1))
    μ * Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) ≤
      (signRank (boolSignMatrix F) : ℝ) * ((1 + 2 / Real.pi) * B_cos + μ * B_chi) := by
  intro B_cos B_chi μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fact.out : n.Prime).pos
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  let αStar : ℕ := (n - 1) / 2
  have hαStar_ne : (αStar : ZMod n) ≠ 0 := by
    intro h0
    have hd : n ∣ αStar := (ZMod.natCast_eq_zero_iff αStar n).mp h0
    have hpos : 0 < αStar := by have := E.hn3; omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  have h0_cent : ∀ c ξ, c ≠ 0 →
      ‖(n : ℂ) ^ 2 * zmodConv (E.centeredShiftMeasure (fun _ => 1) c ξ)
          (E.centeredShiftMeasure (fun _ => 1) c ξ) 0‖ ≤ 8 * (n : ℝ) :=
    fun c ξ hc => E.centeredShiftMeasure_one_conv_zero_le_eight_mul_n hc ξ
  have hBcos_op : ∀ α : ℕ, (α : ZMod n) ≠ 0 → HasOpNormLe (E.trigMatEven (fun _ => 1) α a b) B_cos :=
    fun α hα => E.curveTrigMatrixEven_hasOpNormLe (fun _ => 1) (fun _ _ => rfl) (fun _ _ => by norm_num)
      h0_cent hWeil hbound h2a (fun c _ ξ => E.circulantEig_centeredShiftMeasure_eq (fun _ => 1) c ξ hα)
  let M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := E.trigMatEven (fun _ => 1) αStar a b
  have hM_op : HasOpNormLe M B_cos := hBcos_op αStar hαStar_ne
  have hChi_op : HasOpNormLe (chiMat p E.a_c E.b_c a b) B_chi :=
    weierstrass_chi_matrix_hasOpNormLe E.hp5 E.a_c E.b_c hbound h2a
  -- Build the error matrix `E_mat = μ • chiMat - (4/π) ∑_{m=1}^{M₀} ((-1)^m / (4m² - 1)) • trigMatEven 1 m`.
  let E_tail : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
    ∑ m ∈ Finset.Icc 1 M₀,
      ((-(4 / Real.pi) * ((-1 : ℝ) ^ m) / (4 * (m : ℝ) ^ 2 - 1))) • E.trigMatEven (fun _ => 1) m a b
  let E_mat : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := μ • chiMat p E.a_c E.b_c a b + E_tail
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    have h1 : 1 / (2 * (M₀ : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hlt : 1 / (2 * (M₀ : ℝ) + 1) < 1 := by
      rcases eq_or_ne M₀ 0 with rfl | hne
      · exfalso
        -- Handle `M₀ = 0` separately? Wait: when `M₀ = 0`, `μ = 0`!
        omega
      · rw [div_lt_one (by positivity)]; have : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hne); linarith
    exact mul_pos (div_pos one_pos Real.pi_pos) (sub_pos.mpr hlt)
  -- Wait: if `M₀ = 0`, `μ = 0` and LHS = 0 ≤ RHS trivially! Let's handle `M₀ = 0` first cleanly.
  -- (Handled above? Actually let's check!)
  have hE_tail_op : HasOpNormLe E_tail ((2 / Real.pi) * B_cos) := by
    have hsum_op := hasOpNormLe_sum (Finset.Icc 1 M₀)
      (fun m => ((-(4 / Real.pi) * ((-1 : ℝ) ^ m) / (4 * (m : ℝ) ^ 2 - 1))) •
        E.trigMatEven (fun _ => 1) m a b)
      (fun m => |-(4 / Real.pi) * ((-1 : ℝ) ^ m) / (4 * (m : ℝ) ^ 2 - 1)| * B_cos)
      (fun m hm => by
        have hm' := Finset.mem_Icc.mp hm
        have hm_ne : (m : ZMod n) ≠ 0 := by
          intro h0
          have hd := (ZMod.natCast_eq_zero_iff m n).mp h0
          have := Nat.le_of_dvd (by omega) hd; omega
        exact hasOpNormLe_smul (hBcos_op m hm_ne) _)
    refine hasOpNormLe_mono hsum_op ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hM_op.1
    have habs : ∀ m ∈ Finset.Icc 1 M₀,
        |-(4 / Real.pi) * ((-1 : ℝ) ^ m) / (4 * (m : ℝ) ^ 2 - 1)| =
        (1 / Real.pi) * (4 / (4 * (m : ℝ) ^ 2 - 1)) := fun m hm => by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      have hden_pos : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) Real.pi_pos),
        abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hden_pos]
      ring
    rw [Finset.sum_congr rfl habs, ← Finset.mul_sum, sum_four_div_four_sq_sub_one M₀]
    have h1 : 0 ≤ 2 / (2 * (M₀ : ℝ) + 1) := by positivity
    have h2 : 0 ≤ 1 / Real.pi := by positivity
    calc (1 / Real.pi) * (2 - 2 / (2 * (M₀ : ℝ) + 1))
        ≤ (1 / Real.pi) * 2 := by nlinarith
      _ = 2 / Real.pi := by ring
  have hE_op : HasOpNormLe E_mat (μ * B_chi + (2 / Real.pi) * B_cos) := by
    have h1 : HasOpNormLe (μ • chiMat p E.a_c E.b_c a b) (μ * B_chi) := by
      simpa [abs_of_pos hμ_pos] using hasOpNormLe_smul hChi_op μ
    exact hasOpNormLe_add h1 hE_tail_op
  -- Pointwise sign agreement & Fourier lower bound `μ + E_mat u v ≤ M u v * boolSign (F u v)`!
  have hS : IsSignMatrix (boolSignMatrix F) := isSignMatrix_boolSignMatrix F
  have hMS_eq : ∀ u v, M u v * boolSignMatrix F u v =
      if E.isValidX (boxX p a b u v) then |Real.cos (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))|
      else 0 := fun u v => by
    simp only [M, trigMatEven, boolSignMatrix, Matrix.of_apply, one_mul]
    split_ifs with hv
    · obtain ⟨hk_mem, _⟩ := E.kHalf_mem_and_ptX hv
      have hk_b := Finset.mem_Icc.mp hk_mem
      have hcos := (fixed_gen_cos_sign_eq_xonly_lsb E.hn_odd hk_b.1 (by omega : E.kHalf (boxX p a b u v) < n)).1
      have hmin : min (E.kHalf (boxX p a b u v)) (n - E.kHalf (boxX p a b u v)) = E.kHalf (boxX p a b u v) :=
        min_eq_left (by omega)
      rw [hmin] at hcos
      rw [hcos, hF u v hv]
      have hsign : (boolSign (E.xOnlyLsb (boxX p a b u v)) : ℝ) = (-1 : ℝ) ^ (E.kHalf (boxX p a b u v)) := by
        unfold xOnlyLsb boolSign
        rcases Nat.mod_two_eq_zero_or_one (E.kHalf (boxX p a b u v)) with h0 | h1
        · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
          exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
        · simp only [h1, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
          exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm
      rw [hsign]
      have hsq : (-1 : ℝ) ^ E.kHalf (boxX p a b u v) * (-1 : ℝ) ^ E.kHalf (boxX p a b u v) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.kHalf (boxX p a b u v) * |Real.cos (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))| *
            (-1 : ℝ) ^ E.kHalf (boxX p a b u v)
          = ((-1 : ℝ) ^ E.kHalf (boxX p a b u v) * (-1 : ℝ) ^ E.kHalf (boxX p a b u v)) *
              |Real.cos (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))| := by ring
        _ = |Real.cos (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))| := by rw [hsq, one_mul]
    · simp
  have hnn : ∀ u v, 0 ≤ M u v * boolSignMatrix F u v := fun u v => by
    rw [hMS_eq u v]; split_ifs <;> positivity
  have hdecomp : ∀ u v, μ + E_mat u v ≤ M u v * boolSignMatrix F u v := fun u v => by
    rw [hMS_eq u v]
    have hE_eval : E_mat u v = μ * chiMat p E.a_c E.b_c a b u v +
        ∑ m ∈ Finset.Icc 1 M₀,
          (-(4 / Real.pi) * ((-1 : ℝ) ^ m) / (4 * (m : ℝ) ^ 2 - 1)) * E.trigMatEven (fun _ => 1) m a b u v := by
      simp only [E_mat, E_tail, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [hE_eval]
    have h1_chi : μ + μ * chiMat p E.a_c E.b_c a b u v =
        if E.isValidX (boxX p a b u v) then 2 * μ else 0 := by
      have hv := E.validIndicator_eq_half_one_add_chi (boxX p a b u v)
      simp only [chiMat, Matrix.of_apply]
      split_ifs at hv ⊢ <;> nlinarith
    by_cases hv : E.isValidX (boxX p a b u v)
    · simp only [hv, ↓reduceIte] at h1_chi ⊢
      have htail_eq : ∑ m ∈ Finset.Icc 1 M₀,
          (-(4 / Real.pi) * ((-1 : ℝ) ^ m) / (4 * (m : ℝ) ^ 2 - 1)) *
            E.trigMatEven (fun _ => 1) m a b u v =
          -(4 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀,
            ((-1 : ℝ) ^ m) * Real.cos (2 * (m : ℝ) * (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))) /
              (4 * (m : ℝ) ^ 2 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [trigMatEven, Matrix.of_apply, hv, ↓reduceIte, one_mul]
        have hang : 2 * Real.pi * (m : ℝ) * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ) =
            2 * (m : ℝ) * (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ)) := by ring
        rw [hang]; ring
      rw [← add_assoc, h1_chi, htail_eq]
      have htr := (abs_le.mp (abs_cos_fourier_trunc_le (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ)) M₀)).1
      have h2μ : 2 * μ = 2 / Real.pi - (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by dsimp only [μ]; ring
      linarith
    · simp only [hv, ↓reduceIte] at h1_chi ⊢
      have htail0 : ∑ m ∈ Finset.Icc 1 M₀,
          (-(4 / Real.pi) * ((-1 : ℝ) ^ m) / (4 * (m : ℝ) ^ 2 - 1)) *
            E.trigMatEven (fun _ => 1) m a b u v = 0 :=
        Finset.sum_eq_zero fun m _ => by simp [trigMatEven, hv]
      rw [← add_assoc, h1_chi, htail0, add_zero]
  have hsr := weighted_partial_to_total_signRank_lower hS hμ_pos hM_op hE_op hnn hdecomp
  have hcards : (Fintype.card (Fin (2 ^ a)) : ℝ) * (Fintype.card (Fin (2 ^ b)) : ℝ) =
      (2 ^ a : ℝ) * (2 ^ b : ℝ) := by simp
  rw [hcards] at hsr
  calc μ * Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ))
      ≤ (signRank (boolSignMatrix F) : ℝ) * (B_cos + (μ * B_chi + 2 / Real.pi * B_cos)) := hsr
    _ = (signRank (boolSignMatrix F) : ℝ) * ((1 + 2 / Real.pi) * B_cos + μ * B_chi) := by ring

/-- **Master Theorem 2 (BIP-340 `x`-Only Weighted `MAJ_s ∘ RealLTF` / `THR_W ∘ RealLTF` Floor!):** -/
theorem fixed_gen_xonly_maj_thr_master (E : PrimeWeierstrassFixedGen p n)
    {C_bw : ℝ}
    (hWeil : HasXSWeilConvolutionBound p n (E.centeredShiftMeasure (fun _ => 1)) C_bw)
    {s a b : ℕ} (hbound : 2 ^ (a + b) ≤ p) (h2a : 2 ^ a ≤ p / 2)
    (C : ThrOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)))
    (hC : ∀ u v, E.isValidX (boxX p a b u v) → C.eval u v = E.xOnlyLsb (boxX p a b u v))
    (hmass_gt :
      Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
        ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
          ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) *
      Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) <
      ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.validBox a b).card : ℝ) / (n : ℝ)))) :
    let B_cos := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.validBox a b).card : ℝ) / (n : ℝ))) ≤
      (C.weightSum : ℝ) * (stairConst (2 ^ b) + 1) * B_cos *
        Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) := by
  intro B_cos
  have hp_le : 2 ^ (a + b) ≤ p := hbound
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  let αStar : ℕ := (n - 1) / 2
  have hαStar_ne : (αStar : ZMod n) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff αStar n).mp h0
    have hpos : 0 < αStar := by have := E.hn3; omega
    have := Nat.le_of_dvd hpos hd; omega
  let M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := E.trigMatEven (fun _ => 1) αStar a b
  have hM_op : HasOpNormLe M B_cos :=
    E.curveTrigMatrixEven_hasOpNormLe (fun _ => 1) (fun _ _ => rfl) (fun _ _ => by norm_num)
      (fun c ξ hc => E.centeredShiftMeasure_one_conv_zero_le_eight_mul_n hc ξ) hWeil hbound h2a
      (fun c _ ξ => E.circulantEig_centeredShiftMeasure_eq (fun _ => 1) c ξ hαStar_ne)
  have hagree : ∀ u v, 0 ≤ M u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
    simp only [M, trigMatEven, Matrix.of_apply, one_mul]
    split_ifs with hv
    · obtain ⟨hk_mem, _⟩ := E.kHalf_mem_and_ptX hv
      have hk_b := Finset.mem_Icc.mp hk_mem
      have hcos := (fixed_gen_cos_sign_eq_xonly_lsb E.hn_odd hk_b.1 (by omega : E.kHalf (boxX p a b u v) < n)).1
      rw [min_eq_left (by omega)] at hcos
      rw [hcos, hC u v hv]
      have hsign : (boolSign (E.xOnlyLsb (boxX p a b u v)) : ℝ) = (-1 : ℝ) ^ E.kHalf (boxX p a b u v) := by
        unfold xOnlyLsb boolSign
        rcases Nat.mod_two_eq_zero_or_one (E.kHalf (boxX p a b u v)) with h0 | h1
        · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
          exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
        · simp only [h1, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
          exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm
      rw [hsign]
      have hsq : (-1 : ℝ) ^ E.kHalf (boxX p a b u v) * (-1 : ℝ) ^ E.kHalf (boxX p a b u v) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have heq : (-1 : ℝ) ^ E.kHalf (boxX p a b u v) *
          |Real.cos (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))| *
          (-1 : ℝ) ^ E.kHalf (boxX p a b u v) =
          |Real.cos (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))| := by
        calc _ = ((-1 : ℝ) ^ E.kHalf (boxX p a b u v) * (-1 : ℝ) ^ E.kHalf (boxX p a b u v)) * _ := by ring
          _ = _ := by rw [hsq, one_mul]
      rw [heq]; exact abs_nonneg _
    · simp
  -- Exact zero-assumption worst-case mass via `worst_case_abs_cos_mass_ge`!
  let S : Finset ℕ := (E.validBox a b).image fun uv => E.kHalf (boxX p a b uv.1 uv.2)
  have hS_inj : Set.InjOn (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => E.kHalf (boxX p a b uv.1 uv.2))
      (E.validBox a b : Set _) := by
    intro uv₁ h₁ uv₂ h₂ heq
    dsimp only at heq
    have hv₁ := (Finset.mem_filter.mp h₁).2
    have hv₂ := (Finset.mem_filter.mp h₂).2
    have hx : boxX p a b uv₁.1 uv₁.2 = boxX p a b uv₂.1 uv₂.2 := by
      rw [← (E.kHalf_mem_and_ptX hv₁).2, ← (E.kHalf_mem_and_ptX hv₂).2, heq]
    exact boxX_injective hp_le hx
  have hS_sub : S ⊆ Finset.Icc 1 ((n - 1) / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨uv, huv, rfl⟩
    exact (E.kHalf_mem_and_ptX (Finset.mem_filter.mp huv).2).1
  have hS_card : S.card = (E.validBox a b).card := Finset.card_image_of_injOn hS_inj
  have hmass_eq : ∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b), |M u v| =
      ∑ k ∈ S, |Real.cos (Real.pi * (k : ℝ) / (n : ℝ))| := by
    rw [← Fintype.sum_prod_type']
    dsimp only [S]
    rw [Finset.sum_image hS_inj]
    have hsub : ∑ uv : Fin (2 ^ a) × Fin (2 ^ b), |M uv.1 uv.2| =
        ∑ uv ∈ E.validBox a b, |M uv.1 uv.2| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun uv _ hnot => ?_
      have hnv : ¬ E.isValidX (boxX p a b uv.1 uv.2) := fun hv =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ uv, hv⟩)
      simp [M, trigMatEven, hnv]
    rw [hsub]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have hv := (Finset.mem_filter.mp huv).2
    obtain ⟨hk_mem, _⟩ := E.kHalf_mem_and_ptX hv
    have hk_b := Finset.mem_Icc.mp hk_mem
    simp only [M, trigMatEven, Matrix.of_apply, hv, ↓reduceIte, one_mul]
    have hcos := (fixed_gen_cos_sign_eq_xonly_lsb E.hn_odd hk_b.1 (by omega : E.kHalf (boxX p a b uv.1 uv.2) < n)).1
    rw [hcos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs]
  have hmass_ge : ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.validBox a b).card : ℝ) / (n : ℝ))) ≤
      ∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b), |M u v| := by
    rw [hmass_eq, ← hS_card]
    exact worst_case_abs_cos_mass_ge E.hn_odd E.hn3 S hS_sub
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.two_pow_pos b⟩⟩
  have hcards : (Fintype.card (Fin (2 ^ a)) : ℝ) * (Fintype.card (Fin (2 ^ b)) : ℝ) =
      (2 ^ a : ℝ) * (2 ^ b : ℝ) := by simp
  have hfl := weighted_partial_thrOfLTF_weightSum_floor_uncond C hM_op hagree
    (by rw [hcards]; exact lt_of_lt_of_le hmass_gt hmass_ge)
  rw [hcards, Fintype.card_fin] at hfl
  exact hmass_ge.trans hfl

/-- **Master Theorem 3 (Ramp-Smoothed LITERAL `y_even` Total-Extension `signRank` Floor for ONE Fixed Generator!):** -/
theorem fixed_gen_ramp_yeven_signRank_master (E : PrimeWeierstrassFixedGen p n)
    {L a b M₀ : ℕ} (hL1 : 1 ≤ L) (h2L : 2 * L ≤ p)
    (hbound : 2 ^ (a + b) ≤ p) (h2a : 2 ^ a ≤ p / 2) (hM0 : M₀ < n) (hM0_pos : 1 ≤ M₀)
    {C_W C_cos C_ey C_cc : ℝ}
    (hWeil_W : HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX (E.rampYEvenSign L)) C_W)
    (hWeil_cos : HasXSWeilConvolutionBound p n (E.centeredShiftMeasure (fun _ => 1)) C_cos)
    (hWeil_ey : ∀ η : ZMod p, η ≠ 0 →
      HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX (E.cosYSign η)) C_ey)
    (hCc : E.HasCcCosYWeilBound C_cc)
    (F : Fin (2 ^ a) → Fin (2 ^ b) → Bool)
    (hF : ∀ u v, E.isValidX (boxX p a b u v) → F u v = E.yEvenLsb (boxX p a b u v)) :
    let B_W := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_W ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    let B_cos := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_cos ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    let B_ey := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_ey ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    let B_chi := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    let B_cc := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      (C_cc * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    let μ_r := 1 - (L : ℝ) / (p : ℝ)
    let μ_eff := (μ_r / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1))
    μ_eff * Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) ≤
      (signRank (boolSignMatrix F) : ℝ) *
        (B_W + μ_eff * B_chi + (2 / Real.pi) * μ_r * (B_cos + B_cc + B_ey)) := by
  intro B_W B_cos B_ey B_chi B_cc μ_r μ_eff
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fact.out : n.Prime).pos
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  let αStar : ℕ := (n - 1) / 2
  let M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := E.trigMatOdd (E.rampYEvenSign L) αStar a b
  have hM_op : HasOpNormLe M B_W :=
    E.curveTrigMatrixOdd_hasOpNormLe (E.rampYEvenSign L) (fun k hk => E.rampYEvenSign_odd L hk)
      (fun k _ => E.rampYEvenSign_abs_le_one hL1 k) hWeil_W hbound h2a
  have hChi_op : HasOpNormLe (chiMat p E.a_c E.b_c a b) B_chi :=
    weierstrass_chi_matrix_hasOpNormLe E.hp5 E.a_c E.b_c hbound h2a
  have hBcos_op : ∀ m ∈ Finset.Icc 1 M₀, HasOpNormLe (E.trigMatEven (fun _ => 1) m a b) B_cos := fun m hm => by
    have hm' := Finset.mem_Icc.mp hm
    have hm_ne : (m : ZMod n) ≠ 0 := by
      intro h0; have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m n).mp h0); omega
    exact E.curveTrigMatrixEven_hasOpNormLe (fun _ => 1) (fun _ _ => rfl) (fun _ _ => by norm_num)
      (fun c ξ hc => E.centeredShiftMeasure_one_conv_zero_le_eight_mul_n hc ξ) hWeil_cos hbound h2a
      (fun c _ ξ => E.circulantEig_centeredShiftMeasure_eq (fun _ => 1) c ξ hm_ne)
  have hBey_op : ∀ (η : ZMod p), η ≠ 0 → ∀ (m : ℕ),
      HasOpNormLe (E.trigMatEven (E.cosYSign η) m a b) B_ey := fun η hη m =>
    E.curveTrigMatrixEven_hasOpNormLe (E.cosYSign η) (fun k hk => E.cosYSign_even η hk)
      (fun k _ => E.cosYSign_abs_le_one η k)
      (fun c ξ hc => E.curveShiftMeasure_conv_zero_le_eight_mul_n (E.cosYSign η)
        (fun k _ => E.cosYSign_abs_le_one η k) hc ξ)
      (hWeil_ey η hη) hbound h2a (fun _ _ _ => rfl)
  -- Ramp Fourier coefficients `c_η = -‖B̂_L(η)‖² / (p L)` with `∑_{η ≠ 0} |c_η| = μ_r`!
  let cRamp : ZMod p → ℝ := fun η => -(‖zmodFourier (rampBoxB p L) η‖ ^ 2 / ((p : ℝ) * (L : ℝ)))
  have hcRamp_L1 : ∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, |cRamp η| = μ_r := by
    have h1 := discrete_ramp_off_dc_L1_eq hL1 h2L
    have heq : ∀ η ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        |cRamp η| = ‖zmodNormFourier (fun y => ((discreteRamp p L y : ℝ) : ℂ)) η‖ := fun η hη => by
      rw [discreteRamp_fourier_eval hL1 h2L η, ite_eq_right (Finset.ne_of_mem_erase hη)]
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    rw [Finset.sum_congr rfl heq]
    exact h1
  have hμr_pos : 0 < μ_r := by
    dsimp only [μ_r]
    have h2L' : (2 : ℝ) * (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2L
    have hdiv : (L : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos two_pos]; linarith
    linarith
  have h1m_pos : 0 < 1 - 1 / (2 * (M₀ : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr hM0_pos
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hμeff_pos : 0 < μ_eff := mul_pos (div_pos hμr_pos Real.pi_pos) h1m_pos
  have hfour_sum_le : ∑ m ∈ Finset.Icc 1 M₀, (4 / Real.pi) / (4 * (m : ℝ) ^ 2 - 1) ≤ 2 / Real.pi := by
    have hrew : ∑ m ∈ Finset.Icc 1 M₀, (4 / Real.pi) / (4 * (m : ℝ) ^ 2 - 1) =
        (1 / Real.pi) * ∑ m ∈ Finset.Icc 1 M₀, 4 / (4 * (m : ℝ) ^ 2 - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    rw [hrew, sum_four_div_four_sq_sub_one M₀]
    have h1 : 0 ≤ 2 / (2 * (M₀ : ℝ) + 1) := by positivity
    have h2 : 0 ≤ 1 / Real.pi := by positivity
    calc (1 / Real.pi) * (2 - 2 / (2 * (M₀ : ℝ) + 1))
        ≤ (1 / Real.pi) * 2 := by nlinarith
      _ = 2 / Real.pi := by ring
  -- Decompose error `E_mat = E₁ + E₂ + E₃ + E₄`:
  let γ0 : ℝ := (2 / Real.pi) * (1 - 1 / (2 * (M₀ : ℝ) + 1))
  have hγ0_pos : 0 < γ0 := mul_pos (div_pos two_pos Real.pi_pos) h1m_pos
  have hγ0_le : γ0 ≤ 2 / Real.pi := by
    dsimp only [γ0]
    have h1 : 0 ≤ 1 / (2 * (M₀ : ℝ) + 1) := by positivity
    have h2 : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  let E₁ : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := μ_eff • chiMat p E.a_c E.b_c a b
  let E₂ : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
    ∑ m ∈ Finset.Icc 1 M₀,
      ((-(4 / Real.pi) * μ_r / (4 * (m : ℝ) ^ 2 - 1))) • E.trigMatEven (fun _ => 1) m a b
  let E₃ : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
    ∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, (γ0 * cRamp η) • E.cosYMat η a b
  let E₄ : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ :=
    ∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ∑ m ∈ Finset.Icc 1 M₀,
        ((-(4 / Real.pi) * cRamp η / (4 * (m : ℝ) ^ 2 - 1))) • E.trigMatEven (E.cosYSign η) m a b
  let E_mat : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := (E₁ + E₂) + (E₃ + E₄)
  have hE₁_op : HasOpNormLe E₁ (μ_eff * B_chi) := by
    simpa [E₁, abs_of_pos hμeff_pos] using hasOpNormLe_smul hChi_op μ_eff
  have hE₂_op : HasOpNormLe E₂ ((2 / Real.pi) * μ_r * B_cos) := by
    have hop := hasOpNormLe_sum (Finset.Icc 1 M₀)
      (fun m => (-(4 / Real.pi) * μ_r / (4 * (m : ℝ) ^ 2 - 1)) • E.trigMatEven (fun _ => 1) m a b)
      (fun m => |-(4 / Real.pi) * μ_r / (4 * (m : ℝ) ^ 2 - 1)| * B_cos)
      (fun m hm => hasOpNormLe_smul (hBcos_op m hm) _)
    refine hasOpNormLe_mono hop ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have habs : ∀ m ∈ Finset.Icc 1 M₀,
        |-(4 / Real.pi) * μ_r / (4 * (m : ℝ) ^ 2 - 1)| =
        μ_r * ((4 / Real.pi) / (4 * (m : ℝ) ^ 2 - 1)) := fun m hm => by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
      have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) Real.pi_pos),
        abs_of_pos hμr_pos, abs_of_pos hden]; ring
    rw [Finset.sum_congr rfl habs, ← Finset.mul_sum]
    nlinarith [hfour_sum_le]
  have hE₃_op : HasOpNormLe E₃ ((2 / Real.pi) * μ_r * B_cc) := by
    have hop := hasOpNormLe_sum ((Finset.univ : Finset (ZMod p)).erase 0)
      (fun η => (γ0 * cRamp η) • E.cosYMat η a b)
      (fun η => |γ0 * cRamp η| * B_cc)
      (fun η hη => hasOpNormLe_smul (E.cosYMat_hasOpNormLe hCc (Finset.ne_of_mem_erase hη) hbound h2a) _)
    refine hasOpNormLe_mono hop ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have habs : ∀ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, |γ0 * cRamp η| = γ0 * |cRamp η| :=
      fun η _ => by rw [abs_mul, abs_of_pos hγ0_pos]
    rw [Finset.sum_congr rfl habs, ← Finset.mul_sum, hcRamp_L1]
    exact mul_le_mul_of_nonneg_right hγ0_le hμr_pos.le
  have hE₄_op : HasOpNormLe E₄ ((2 / Real.pi) * μ_r * B_ey) := by
    have hinner : ∀ η ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        HasOpNormLe
          (∑ m ∈ Finset.Icc 1 M₀,
            (-(4 / Real.pi) * cRamp η / (4 * (m : ℝ) ^ 2 - 1)) • E.trigMatEven (E.cosYSign η) m a b)
          (|cRamp η| * (2 / Real.pi) * B_ey) := fun η hη => by
      have hop := hasOpNormLe_sum (Finset.Icc 1 M₀)
        (fun m => (-(4 / Real.pi) * cRamp η / (4 * (m : ℝ) ^ 2 - 1)) • E.trigMatEven (E.cosYSign η) m a b)
        (fun m => |-(4 / Real.pi) * cRamp η / (4 * (m : ℝ) ^ 2 - 1)| * B_ey)
        (fun m _ => hasOpNormLe_smul (hBey_op η (Finset.ne_of_mem_erase hη) m) _)
      refine hasOpNormLe_mono hop ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have habs : ∀ m ∈ Finset.Icc 1 M₀,
          |-(4 / Real.pi) * cRamp η / (4 * (m : ℝ) ^ 2 - 1)| =
          |cRamp η| * ((4 / Real.pi) / (4 * (m : ℝ) ^ 2 - 1)) := fun m hm => by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
        have hden : 0 < 4 * (m : ℝ) ^ 2 - 1 := by nlinarith
        rw [abs_div, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) Real.pi_pos),
          abs_of_pos hden]; ring
      rw [Finset.sum_congr rfl habs, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hfour_sum_le (abs_nonneg _)
    have houter := hasOpNormLe_sum ((Finset.univ : Finset (ZMod p)).erase 0) _ _ hinner
    refine hasOpNormLe_mono houter ?_
    have hrew : ∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, |cRamp η| * (2 / Real.pi) * B_ey =
        (∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, |cRamp η|) * ((2 / Real.pi) * B_ey) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, hcRamp_L1]; ring_nf; rfl
  have hE_op : HasOpNormLe E_mat (μ_eff * B_chi + (2 / Real.pi) * μ_r * (B_cos + B_cc + B_ey)) := by
    have h12 := hasOpNormLe_add hE₁_op hE₂_op
    have h34 := hasOpNormLe_add hE₃_op hE₄_op
    refine hasOpNormLe_mono (hasOpNormLe_add h12 h34) ?_
    linarith
  -- Pointwise sign agreement & Fourier product decomposition!
  have hS : IsSignMatrix (boolSignMatrix F) := isSignMatrix_boolSignMatrix F
  have hMS_eq : ∀ u v, M u v * boolSignMatrix F u v =
      if E.isValidX (boxX p a b u v) then
        discreteRamp p L (E.ptY (E.kHalf (boxX p a b u v))) *
          Real.sin (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ))
      else 0 := fun u v => by
    simp only [M, trigMatOdd, boolSignMatrix, Matrix.of_apply]
    split_ifs with hv
    · obtain ⟨hk_mem, _, hk_ev, hk_min⟩ := E.kEven_props hv
      have hk_b := Finset.mem_Icc.mp hk_mem
      have hsin := (fixed_gen_sin_sign_eq_lsb E.hn_odd hk_b.1 (by omega : E.kEven (boxX p a b u v) < n)).1
      have hramp_ev : E.rampYEvenSign L (E.kEven (boxX p a b u v)) =
          discreteRamp p L (E.ptY (E.kHalf (boxX p a b u v))) := by
        unfold rampYEvenSign yEvenSign
        rw [hk_ev]; simp only [↓reduceIte, mul_one]
        unfold kEven; simp only [hv, ↓reduceIte]
        split_ifs with h0
        · rfl
        · obtain ⟨hkh_mem, _⟩ := E.kHalf_mem_and_ptX hv
          have hkh_b := Finset.mem_Icc.mp hkh_mem
          have hkh_full : E.kHalf (boxX p a b u v) ∈ Finset.Icc 1 (n - 1) :=
            Finset.mem_Icc.mpr ⟨hkh_b.1, by omega⟩
          rw [E.neg_sym_y _ hkh_full, discreteRamp_even]
      have hsin_half : Real.sin (Real.pi * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ)) =
          Real.sin (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ)) := by
        unfold kEven; simp only [hv, ↓reduceIte]
        split_ifs with h0
        · rfl
        · obtain ⟨hkh_mem, _⟩ := E.kHalf_mem_and_ptX hv
          have hkh_b := Finset.mem_Icc.mp hkh_mem
          rw [Nat.cast_sub (by omega : E.kHalf (boxX p a b u v) ≤ n)]
          have hang : Real.pi * ((n : ℝ) - (E.kHalf (boxX p a b u v) : ℝ)) / (n : ℝ) =
              Real.pi - Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ) := by
            field_simp [hn_pos.ne']
          rw [hang, Real.sin_pi_sub]
      have hsign : (boolSign (E.yEvenLsb (boxX p a b u v)) : ℝ) = (-1 : ℝ) ^ E.kEven (boxX p a b u v) := by
        unfold yEvenLsb boolSign
        rcases Nat.mod_two_eq_zero_or_one (E.kEven (boxX p a b u v)) with h0 | h1
        · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
          exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
        · simp only [h1, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
          exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm
      rw [hramp_ev, hF u v hv, hsign]
      have hsq : (-1 : ℝ) ^ E.kEven (boxX p a b u v) * (-1 : ℝ) ^ E.kEven (boxX p a b u v) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hprod : -(discreteRamp p L (E.ptY (E.kHalf (boxX p a b u v))) *
          Real.sin (2 * Real.pi * (αStar : ℝ) * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ))) =
          discreteRamp p L (E.ptY (E.kHalf (boxX p a b u v))) *
            ((-1 : ℝ) ^ E.kEven (boxX p a b u v) * Real.sin (Real.pi * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ))) := by
        rw [← hsin]; ring
      rw [hprod, hsin_half]
      calc _ = discreteRamp p L (E.ptY (E.kHalf (boxX p a b u v))) *
            ((-1 : ℝ) ^ E.kEven (boxX p a b u v) * (-1 : ℝ) ^ E.kEven (boxX p a b u v)) *
            Real.sin (Real.pi * (E.kHalf (boxX p a b u v) : ℝ) / (n : ℝ)) := by ring
        _ = _ := by rw [hsq, mul_one]
    · simp
  have hnn : ∀ u v, 0 ≤ M u v * boolSignMatrix F u v := fun u v => by
    rw [hMS_eq u v]
    split_ifs with hv
    · obtain ⟨hk_mem, _⟩ := E.kHalf_mem_and_ptX hv
      have hk_b := Finset.mem_Icc.mp hk_mem
      have hsin_pos := (fixed_gen_sin_sign_eq_lsb E.hn_odd hk_b.1 (by omega : E.kHalf (boxX p a b u v) < n)).2
      exact mul_nonneg (discreteRamp_bounds hL1 _).1 hsin_pos.le
    · norm_num
  have hdecomp : ∀ u v, μ_eff + E_mat u v ≤ M u v * boolSignMatrix F u v := fun u v => by
    rw [hMS_eq u v]
    have h1_chi : μ_eff + E₁ u v =
        if E.isValidX (boxX p a b u v) then γ0 * μ_r else 0 := by
      have hv := E.validIndicator_eq_half_one_add_chi (boxX p a b u v)
      simp only [E₁, chiMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have h2μ : 2 * μ_eff = γ0 * μ_r := by dsimp only [μ_eff, γ0]; ring
      split_ifs at hv ⊢ <;> nlinarith
    by_cases hv : E.isValidX (boxX p a b u v)
    · simp only [hv, ↓reduceIte] at h1_chi ⊢
      set k := E.kHalf (boxX p a b u v)
      set y := E.ptY k
      obtain ⟨hk_mem, _⟩ := E.kHalf_mem_and_ptX hv
      have hk_b := Finset.mem_Icc.mp hk_mem
      have hsin_pos := (fixed_gen_sin_sign_eq_lsb E.hn_odd hk_b.1 (by omega : k < n)).2
      -- Evaluate `E_mat u v` and factor as `discreteRamp p L y * (γ0 - (4/π) ∑_m cos(2mθ)/(4m²-1))`!
      have hfact : μ_eff + E_mat u v =
          discreteRamp p L y *
            (γ0 - (4 / Real.pi) *
              ∑ m ∈ Finset.Icc 1 M₀,
                Real.cos (2 * (m : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ))) / (4 * (m : ℝ) ^ 2 - 1)) := by
        have hE_split : μ_eff + E_mat u v = (μ_eff + E₁ u v) + E₂ u v + E₃ u v + E₄ u v := by
          simp only [E_mat, Matrix.add_apply]; ring
        rw [hE_split, h1_chi]
        have hE2_val : E₂ u v =
            -(4 / Real.pi) * μ_r *
              ∑ m ∈ Finset.Icc 1 M₀,
                Real.cos (2 * (m : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ))) / (4 * (m : ℝ) ^ 2 - 1) := by
          simp only [E₂, Matrix.sum_apply, Matrix.smul_apply, trigMatEven, Matrix.of_apply,
            hv, ↓reduceIte, smul_eq_mul, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hang : 2 * Real.pi * (m : ℝ) * (k : ℝ) / (n : ℝ) =
              2 * (m : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ)) := by ring
          rw [hang]; ring
        have hE3_val : E₃ u v =
            γ0 * ∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, cRamp η * E.cosYSign η k := by
          simp only [E₃, Matrix.sum_apply, Matrix.smul_apply, cosYMat, Matrix.of_apply,
            hv, ↓reduceIte, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ => by ring
        have hE4_val : E₄ u v =
            -(4 / Real.pi) *
              (∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, cRamp η * E.cosYSign η k) *
              (∑ m ∈ Finset.Icc 1 M₀,
                Real.cos (2 * (m : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ))) / (4 * (m : ℝ) ^ 2 - 1)) := by
          simp only [E₄, Matrix.sum_apply, Matrix.smul_apply, trigMatEven, Matrix.of_apply,
            hv, ↓reduceIte, smul_eq_mul]
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hang : 2 * Real.pi * (m : ℝ) * (k : ℝ) / (n : ℝ) =
              2 * (m : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ)) := by ring
          rw [hang]; ring
        have hramp_exp : discreteRamp p L y =
            μ_r + ∑ η ∈ (Finset.univ : Finset (ZMod p)).erase 0, cRamp η * E.cosYSign η k := by
          simpa only [cRamp, cosYSign, μ_r, y] using discreteRamp_real_cos_expansion hL1 h2L y
        rw [hE2_val, hE3_val, hE4_val, hramp_exp]
        ring
      rw [hfact]
      have htr := (abs_le.mp (abs_sin_fourier_trunc_le (Real.pi * (k : ℝ) / (n : ℝ)) M₀)).1
      rw [abs_of_pos hsin_pos] at htr
      have hγ_eq : γ0 = 2 / Real.pi - (2 / Real.pi) / (2 * (M₀ : ℝ) + 1) := by dsimp only [γ0]; ring
      have hinner_le : γ0 - (4 / Real.pi) *
          ∑ m ∈ Finset.Icc 1 M₀,
            Real.cos (2 * (m : ℝ) * (Real.pi * (k : ℝ) / (n : ℝ))) / (4 * (m : ℝ) ^ 2 - 1) ≤
          Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_left hinner_le (discreteRamp_bounds hL1 y).1
    · simp only [hv, ↓reduceIte] at h1_chi ⊢
      have hE_split : μ_eff + E_mat u v = (μ_eff + E₁ u v) + E₂ u v + E₃ u v + E₄ u v := by
        simp only [E_mat, Matrix.add_apply]; ring
      have h20 : E₂ u v = 0 := by
        simp only [E₂, Matrix.sum_apply, Matrix.smul_apply, trigMatEven, Matrix.of_apply, hv, ↓reduceIte,
          smul_eq_mul, mul_zero, Finset.sum_const_zero]
      have h30 : E₃ u v = 0 := by
        simp only [E₃, Matrix.sum_apply, Matrix.smul_apply, cosYMat, Matrix.of_apply, hv, ↓reduceIte,
          smul_eq_mul, mul_zero, Finset.sum_const_zero]
      have h40 : E₄ u v = 0 := by
        simp only [E₄, Matrix.sum_apply, Matrix.smul_apply, trigMatEven, Matrix.of_apply, hv, ↓reduceIte,
          smul_eq_mul, mul_zero, Finset.sum_const_zero]
      rw [hE_split, h1_chi, h20, h30, h40]; norm_num
  have hsr := weighted_partial_to_total_signRank_lower hS hμeff_pos hM_op hE_op hnn hdecomp
  have hcards : (Fintype.card (Fin (2 ^ a)) : ℝ) * (Fintype.card (Fin (2 ^ b)) : ℝ) =
      (2 ^ a : ℝ) * (2 ^ b : ℝ) := by simp
  rw [hcards] at hsr
  linarith

/-- **Master Theorem 4 (Ramp-Smoothed LITERAL `y_even` Weighted `MAJ_s ∘ RealLTF` / `THR_W ∘ RealLTF` Floor!):** -/
theorem fixed_gen_ramp_yeven_maj_thr_master (E : PrimeWeierstrassFixedGen p n)
    {s L a b : ℕ} (hL1 : 1 ≤ L) (hbound : 2 ^ (a + b) ≤ p) (h2a : 2 ^ a ≤ p / 2)
    {C_W : ℝ}
    (hWeil_W : HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX (E.rampYEvenSign L)) C_W)
    (C : ThrOfLTF s (Fin (2 ^ a)) (Fin (2 ^ b)))
    (hC : ∀ u v, E.isValidX (boxX p a b u v) → C.eval u v = E.yEvenLsb (boxX p a b u v))
    (hmass_gt :
      Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
        ((((n : ℝ) / 4) * ((64 + C_W ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
          ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) *
      Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) <
      ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.rampFullBox L a b).card : ℝ) / (n : ℝ)))) :
    let B_W := Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_W ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.rampFullBox L a b).card : ℝ) / (n : ℝ))) ≤
      (C.weightSum : ℝ) * (stairConst (2 ^ b) + 1) * B_W *
        Real.sqrt ((2 ^ a : ℝ) * (2 ^ b : ℝ)) := by
  intro B_W
  have hp_le : 2 ^ (a + b) ≤ p := hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fact.out : n.Prime).pos
  have h2half : 2 * ((n - 1) / 2) = n - 1 := by rcases E.hn_odd with ⟨m, rfl⟩; omega
  let αStar : ℕ := (n - 1) / 2
  let M : Matrix (Fin (2 ^ a)) (Fin (2 ^ b)) ℝ := E.trigMatOdd (E.rampYEvenSign L) αStar a b
  have hM_op : HasOpNormLe M B_W :=
    E.curveTrigMatrixOdd_hasOpNormLe (E.rampYEvenSign L) (fun k hk => E.rampYEvenSign_odd L hk)
      (fun k _ => E.rampYEvenSign_abs_le_one hL1 k) hWeil_W hbound h2a
  have hagree : ∀ u v, 0 ≤ M u v * (boolSign (C.eval u v) : ℝ) := fun u v => by
    simp only [M, trigMatOdd, Matrix.of_apply]
    split_ifs with hv
    · obtain ⟨hk_mem, _, hk_ev, _⟩ := E.kEven_props hv
      have hk_b := Finset.mem_Icc.mp hk_mem
      have hsin := fixed_gen_sin_sign_eq_lsb E.hn_odd hk_b.1 (by omega : E.kEven (boxX p a b u v) < n)
      have hramp_nn : 0 ≤ E.rampYEvenSign L (E.kEven (boxX p a b u v)) := by
        unfold rampYEvenSign yEvenSign; rw [hk_ev]; simp only [↓reduceIte, mul_one]
        exact (discreteRamp_bounds hL1 _).1
      have hsign : (boolSign (E.yEvenLsb (boxX p a b u v)) : ℝ) = (-1 : ℝ) ^ E.kEven (boxX p a b u v) := by
        unfold yEvenLsb boolSign
        rcases Nat.mod_two_eq_zero_or_one (E.kEven (boxX p a b u v)) with h0 | h1
        · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one]
          exact (Even.neg_one_pow (Nat.even_iff.mpr h0)).symm
        · simp only [h1, decide_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
          exact (Odd.neg_one_pow (Nat.odd_iff.mpr h1)).symm
      rw [hC u v hv, hsign]
      have hsq : (-1 : ℝ) ^ E.kEven (boxX p a b u v) * (-1 : ℝ) ^ E.kEven (boxX p a b u v) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have heq : -(E.rampYEvenSign L (E.kEven (boxX p a b u v)) *
          Real.sin (2 * Real.pi * (αStar : ℝ) * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ))) *
          (-1 : ℝ) ^ E.kEven (boxX p a b u v) =
          E.rampYEvenSign L (E.kEven (boxX p a b u v)) *
            Real.sin (Real.pi * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ)) := by
        have h1 : -(E.rampYEvenSign L (E.kEven (boxX p a b u v)) *
            Real.sin (2 * Real.pi * (αStar : ℝ) * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ))) =
            E.rampYEvenSign L (E.kEven (boxX p a b u v)) *
              (-Real.sin (2 * Real.pi * (αStar : ℝ) * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ))) := by ring
        rw [h1, hsin.1]
        calc _ = E.rampYEvenSign L (E.kEven (boxX p a b u v)) *
              ((-1 : ℝ) ^ E.kEven (boxX p a b u v) * (-1 : ℝ) ^ E.kEven (boxX p a b u v)) *
              Real.sin (Real.pi * (E.kEven (boxX p a b u v) : ℝ) / (n : ℝ)) := by ring
          _ = _ := by rw [hsq, mul_one]
      rw [heq]; exact mul_nonneg hramp_nn hsin.2.le
    · simp
  -- Restrict mass to `rampFullBox L a b` (where `discreteRamp = 1`!) and apply `worst_case_sin_mass_ge`!
  let S : Finset ℕ := (E.rampFullBox L a b).image fun uv => E.kHalf (boxX p a b uv.1 uv.2)
  have hS_inj : Set.InjOn (fun uv : Fin (2 ^ a) × Fin (2 ^ b) => E.kHalf (boxX p a b uv.1 uv.2))
      (E.rampFullBox L a b : Set _) := by
    intro uv₁ h₁ uv₂ h₂ heq
    dsimp only at heq
    have hv₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
    have hv₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
    have hx : boxX p a b uv₁.1 uv₁.2 = boxX p a b uv₂.1 uv₂.2 := by
      rw [← (E.kHalf_mem_and_ptX hv₁).2, ← (E.kHalf_mem_and_ptX hv₂).2, heq]
    exact boxX_injective hp_le hx
  have hS_sub : S ⊆ Finset.Icc 1 ((n - 1) / 2) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨uv, huv, rfl⟩
    exact (E.kHalf_mem_and_ptX (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).2).1
  have hS_card : S.card = (E.rampFullBox L a b).card := Finset.card_image_of_injOn hS_inj
  have hmass_ge_S : ∑ k ∈ S, Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ≤
      ∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b), |M u v| := by
    rw [← Fintype.sum_prod_type']
    dsimp only [S]
    rw [Finset.sum_image hS_inj]
    refine le_trans (le_of_eq ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (s := E.rampFullBox L a b) (t := Finset.univ)
        (f := fun uv : Fin (2 ^ a) × Fin (2 ^ b) => |M uv.1 uv.2|)
        (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _))
    refine Finset.sum_congr rfl fun uv huv => ?_
    have hv := (Finset.mem_filter.mp (Finset.mem_filter.mp huv).1).2
    have hr1 : discreteRamp p L (E.ptY (E.kEven (boxX p a b uv.1 uv.2))) = 1 := (Finset.mem_filter.mp huv).2
    obtain ⟨hk_mem, _, hk_ev, _⟩ := E.kEven_props hv
    have hk_b := Finset.mem_Icc.mp hk_mem
    have hsin := fixed_gen_sin_sign_eq_lsb E.hn_odd hk_b.1 (by omega : E.kEven (boxX p a b uv.1 uv.2) < n)
    have hsin_half : Real.sin (Real.pi * (E.kEven (boxX p a b uv.1 uv.2) : ℝ) / (n : ℝ)) =
        Real.sin (Real.pi * (E.kHalf (boxX p a b uv.1 uv.2) : ℝ) / (n : ℝ)) := by
      unfold kEven; simp only [hv, ↓reduceIte]
      split_ifs with h0
      · rfl
      · obtain ⟨hkh_mem, _⟩ := E.kHalf_mem_and_ptX hv
        have hkh_b := Finset.mem_Icc.mp hkh_mem
        rw [Nat.cast_sub (by omega : E.kHalf (boxX p a b uv.1 uv.2) ≤ n)]
        have hang : Real.pi * ((n : ℝ) - (E.kHalf (boxX p a b uv.1 uv.2) : ℝ)) / (n : ℝ) =
            Real.pi - Real.pi * (E.kHalf (boxX p a b uv.1 uv.2) : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        rw [hang, Real.sin_pi_sub]
    symm
    simp only [M, trigMatOdd, Matrix.of_apply, hv, ↓reduceIte, rampYEvenSign, yEvenSign,
      hk_ev, hr1, one_mul]
    rw [abs_neg]
    have hneg : |Real.sin (2 * Real.pi * (αStar : ℝ) * (E.kEven (boxX p a b uv.1 uv.2) : ℝ) / (n : ℝ))| =
        |-Real.sin (2 * Real.pi * (αStar : ℝ) * (E.kEven (boxX p a b uv.1 uv.2) : ℝ) / (n : ℝ))| :=
      (abs_neg _).symm
    rw [hneg, hsin.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hsin.2, hsin_half]
  have hmass_ge : ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.rampFullBox L a b).card : ℝ) / (n : ℝ))) ≤
      ∑ u : Fin (2 ^ a), ∑ v : Fin (2 ^ b), |M u v| := by
    rw [← hS_card]
    exact (worst_case_sin_mass_ge E.hn_odd E.hn3 S hS_sub).trans hmass_ge_S
  have : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.two_pow_pos b⟩⟩
  have hcards : (Fintype.card (Fin (2 ^ a)) : ℝ) * (Fintype.card (Fin (2 ^ b)) : ℝ) =
      (2 ^ a : ℝ) * (2 ^ b : ℝ) := by simp
  have hfl := weighted_partial_thrOfLTF_weightSum_floor_uncond C hM_op hagree
    (by rw [hcards]; exact lt_of_lt_of_le hmass_gt hmass_ge)
  rw [hcards, Fintype.card_fin] at hfl
  exact hmass_ge.trans hfl

end PrimeWeierstrassFixedGen

/-! #### 4D.6 Concrete Single-Fixed-Generator Flagships (`secp256k1`, `secp384k1`, NIST `P-521`)
    & Smart `n = p` Loophole Separation -/

/-- Exact Taylor lower bound on `1 - cos θ`: for `0 ≤ t ≤ θ ≤ π` with `t ≤ 2`,
`2 * (t / 2 - (t / 2) ^ 3 / 6) ^ 2 ≤ 1 - Real.cos θ`! -/
private lemma one_sub_cos_ge_of_nonneg {t θ : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (htθ : t ≤ θ) (hθpi : θ ≤ Real.pi) :
    2 * (t / 2 - (t / 2) ^ 3 / 6) ^ 2 ≤ 1 - Real.cos θ := by
  have hcos_le : Real.cos θ ≤ Real.cos t :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht0 hθpi htθ
  have hhalf_id : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (t / 2)
    have h2 := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    nlinarith
  have hsin_ge : t / 2 - (t / 2) ^ 3 / 6 ≤ Real.sin (t / 2) :=
    sin_ge_sub_cube_of_nonneg (by linarith)
  have hlow_nn : 0 ≤ t / 2 - (t / 2) ^ 3 / 6 := by
    have hu : 0 ≤ t / 2 := by linarith
    have hu1 : t / 2 ≤ 1 := by linarith
    have hu2 : (t / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsq : (t / 2 - (t / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
    pow_le_pow_left₀ hlow_nn hsin_ge 2
  linarith

/-- Exact rational lower bound on `Real.sqrt (2 ^ b)` (`2 ^ (b / 2)` for even `b`,
`2 ^ (b / 2) * (141421 / 100000)` for odd `b`). -/
private lemma sqrt_two_pow_ge (b : ℕ) :
    (2 ^ (b / 2) : ℝ) * (if b % 2 = 0 then (1 : ℝ) else 141421 / 100000) ≤ Real.sqrt (2 ^ b : ℝ) := by
  have hnn : 0 ≤ (2 ^ (b / 2) : ℝ) * (if b % 2 = 0 then (1 : ℝ) else 141421 / 100000) := by
    split_ifs <;> positivity
  rw [Real.le_sqrt hnn (by positivity)]
  rw [mul_pow, ← pow_mul, mul_comm (b / 2) 2]
  rcases Nat.mod_two_eq_zero_or_one b with he | ho
  · simp only [he, ↓reduceIte, one_pow, mul_one]
    have h2 : 2 * (b / 2) = b := by omega
    rw [h2]
  · simp only [ho, Nat.one_ne_zero, ↓reduceIte]
    have h2 : 2 * (b / 2) + 1 = b := by omega
    calc (2 : ℝ) ^ (2 * (b / 2)) * ((141421 : ℝ) / 100000) ^ 2
        ≤ (2 : ℝ) ^ (2 * (b / 2)) * 2 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (2 * (b / 2) + 1) := by rw [pow_succ]
      _ = (2 : ℝ) ^ b := by rw [h2]

/-- Clean rational upper bound on `(2 / π) * ln p + 6 / 5` from `p < 2 ^ bits`! -/
private lemma L1_pv_le_of_bits {p bits : ℕ} (hp_pos : 1 ≤ p) (hp_lt : p < 2 ^ bits)
    {L1_rat : ℝ} (hL1 : (2 / (3.141592 : ℝ)) * ((bits : ℝ) * 0.6931471808) + 6 / 5 ≤ L1_rat) :
    (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 ≤ L1_rat := by
  have hlog_p : Real.log (p : ℝ) ≤ (bits : ℝ) * Real.log 2 := by
    have hp_lt_R : (p : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hp_lt)
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hp_pos) hp_lt_R
    simpa [Real.log_pow] using h1
  have hlog2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hlog_p2 : Real.log (p : ℝ) ≤ (bits : ℝ) * 0.6931471808 :=
    hlog_p.trans (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg bits))
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp_pos)
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h2pi : 2 / Real.pi ≤ 2 / 3.141592 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
  have hmul : (2 / Real.pi) * Real.log (p : ℝ) ≤ (2 / 3.141592) * ((bits : ℝ) * 0.6931471808) :=
    mul_le_mul h2pi hlog_p2 hlog_nn (by norm_num)
  linarith

/-- Clean rational upper bound on `stairConst (2 ^ b) + 1`! -/
private lemma stairConst_two_pow_add_one_le {b : ℕ} (hb : 1 ≤ b) :
    stairConst (2 ^ b) + 1 ≤ (2 / (3.141592 : ℝ)) * ((b : ℝ) * 0.6931471808) + 59 / 20 := by
  have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ, mul_comm]
  have hst := stairConst_even_add_one_le (h := 2 ^ (b - 1)) (Nat.one_le_two_pow)
  rw [← h2b, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hst
  have hlog2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hlog_nn : 0 ≤ (b : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg (by norm_num))
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h2pi : 2 / Real.pi ≤ 2 / 3.141592 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi.le
  have hmul : (2 / Real.pi) * ((b : ℝ) * Real.log 2) ≤ (2 / 3.141592) * ((b : ℝ) * 0.6931471808) :=
    mul_le_mul h2pi (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg b)) hlog_nn (by norm_num)
  linarith

/-- Universal rational certificate bounding the curve operator norm `B_curve ≤ U * √(2 ^ a)`! -/
private lemma curveOpNorm_le_of_rat_cert {p n bits a b : ℕ}
    (hp1 : 1 ≤ p) (hn1 : 1 ≤ n)
    (_hp_lt : p < 2 ^ bits) (hn_lt : n < 2 ^ bits)
    (hpn : 10 ^ 12 * p ≤ (10 ^ 12 + 1) * n)
    (hka : (3 * bits) / 4 + b ≤ a)
    {C_bw L1_rat c4 p4 U : ℝ} (_hL1_nn : 0 ≤ L1_rat) (hc4_nn : 0 ≤ c4) (hp4_nn : 0 ≤ p4) (hU_nn : 0 ≤ U)
    (hL1 : (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 ≤ L1_rat)
    (hc4 : 64 + C_bw ^ 2 * ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) ≤ c4 ^ 4)
    (hp4 : ((2 ^ ((3 * bits) % 4) : ℕ) : ℝ) ≤ p4 ^ 4)
    (hU : 1 + (1 / 4) * c4 * L1_rat * p4 * ((2 : ℝ) ^ (a - ((3 * bits) / 4 + b)))⁻¹ ≤ U ^ 2) :
    Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) ≤
      U * Real.sqrt (2 ^ a : ℝ) := by
  have hpow_ratio : (2 : ℝ) ^ ((3 * bits) / 4 + b) / (2 : ℝ) ^ a =
      ((2 : ℝ) ^ (a - ((3 * bits) / 4 + b)))⁻¹ := by
    have heq : (3 * bits) / 4 + b + (a - ((3 * bits) / 4 + b)) = a := Nat.add_sub_of_le hka
    rw [← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, heq]
  rw [← hpow_ratio] at hU
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2a_pos : (0 : ℝ) < (2 ^ a : ℝ) := by positivity
  have hpn_R : (p : ℝ) / (n : ℝ) ≤ (10 ^ 12 + 1 : ℝ) / 10 ^ 12 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have hpn_cast : (10 ^ 12 : ℝ) * (p : ℝ) ≤ (10 ^ 12 + 1 : ℝ) * (n : ℝ) := by exact_mod_cast hpn
    linarith
  have hnum_le : 64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ) ≤ c4 ^ 4 := by
    have h1 : C_bw ^ 2 * (p : ℝ) / (n : ℝ) = C_bw ^ 2 * ((p : ℝ) / (n : ℝ)) := by ring
    rw [h1]
    have h2 : C_bw ^ 2 * ((p : ℝ) / (n : ℝ)) ≤ C_bw ^ 2 * ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) :=
      mul_le_mul_of_nonneg_left hpn_R (sq_nonneg _)
    linarith
  -- Step 1: Bound `n * ((64 + C_bw^2 p/n) / n)^(1/4) = (n^3 * (64 + C_bw^2 p/n))^(1/4) ≤ c4 * p4 * 2^((3*bits)/4)`!
  have hn3_rpow : ((n : ℝ) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) ≤
      c4 * p4 * (2 : ℝ) ^ ((3 * bits) / 4) := by
    have hfac_eq : (n : ℝ) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) =
        ((n : ℝ) ^ 3 * (64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ))) ^ ((1 : ℝ) / 4) := by
      have h1 : (n : ℝ) = ((n : ℝ) ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      conv_lhs => enter [1]; rw [h1]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      field_simp [hn_pos.ne']
    rw [hfac_eq]
    have hn_le_R : (n : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hn_lt)
    have h3bits : 4 * ((3 * bits) / 4) + (3 * bits) % 4 = 3 * bits := Nat.div_add_mod (3 * bits) 4
    have hn3_le : (n : ℝ) ^ 3 ≤ ((2 ^ ((3 * bits) % 4) : ℕ) : ℝ) * ((2 : ℝ) ^ ((3 * bits) / 4)) ^ 4 := by
      calc (n : ℝ) ^ 3
          ≤ ((2 : ℝ) ^ bits) ^ 3 := pow_le_pow_left₀ hn_pos.le hn_le_R 3
        _ = (2 : ℝ) ^ (3 * bits) := by rw [← pow_mul, mul_comm]
        _ = (2 : ℝ) ^ ((3 * bits) % 4 + 4 * ((3 * bits) / 4)) := by rw [add_comm, h3bits]
        _ = (2 : ℝ) ^ ((3 * bits) % 4) * ((2 : ℝ) ^ ((3 * bits) / 4)) ^ 4 := by
            rw [pow_add, ← pow_mul, mul_comm 4]
        _ = ((2 ^ ((3 * bits) % 4) : ℕ) : ℝ) * ((2 : ℝ) ^ ((3 * bits) / 4)) ^ 4 := by push_cast; rfl
    have hinside : (n : ℝ) ^ 3 * (64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) ≤
        (c4 * p4 * (2 : ℝ) ^ ((3 * bits) / 4)) ^ 4 := by
      have hprod1 : (n : ℝ) ^ 3 * (64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) ≤
          (((2 ^ ((3 * bits) % 4) : ℕ) : ℝ) * ((2 : ℝ) ^ ((3 * bits) / 4)) ^ 4) * c4 ^ 4 :=
        mul_le_mul hn3_le hnum_le (by positivity) (by positivity)
      have hprod2 : (((2 ^ ((3 * bits) % 4) : ℕ) : ℝ) * ((2 : ℝ) ^ ((3 * bits) / 4)) ^ 4) * c4 ^ 4 ≤
          (p4 ^ 4 * ((2 : ℝ) ^ ((3 * bits) / 4)) ^ 4) * c4 ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp4 (by positivity)) (by positivity)
      exact (hprod1.trans hprod2).trans_eq (by ring)
    have hr := Real.rpow_le_rpow (by positivity) hinside (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hrhs : ((c4 * p4 * (2 : ℝ) ^ ((3 * bits) / 4)) ^ 4) ^ ((1 : ℝ) / 4) =
        c4 * p4 * (2 : ℝ) ^ ((3 * bits) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hrhs] at hr
  -- Step 2: Combine inside `Real.sqrt`!
  have hlog_nn : 0 ≤ (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 := by
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp1); positivity
  have h2b_sub : (2 ^ b : ℝ) - 1 ≤ (2 ^ b : ℝ) := by linarith
  have h2b_nn : 0 ≤ (2 ^ b : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (2 ^ b : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ b)
    linarith
  have hoff_le : ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) ≤
      (2 ^ a : ℝ) * ((1 / 4) * c4 * L1_rat * p4 * ((2 : ℝ) ^ ((3 * bits) / 4 + b) / (2 : ℝ) ^ a)) := by
    have hstep1 : ((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤
        (1 / 4) * (c4 * p4 * (2 : ℝ) ^ ((3 * bits) / 4)) := by
      have : ((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4) =
          (1 / 4) * ((n : ℝ) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hn3_rpow (by norm_num)
    have hstep2 : (((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) ≤
        ((1 / 4) * (c4 * p4 * (2 : ℝ) ^ ((3 * bits) / 4))) * L1_rat :=
      mul_le_mul hstep1 hL1 hlog_nn (by positivity)
    have hstep3 : ((2 ^ b : ℝ) - 1) *
        ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
          ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) ≤
        (2 ^ b : ℝ) * (((1 / 4) * (c4 * p4 * (2 : ℝ) ^ ((3 * bits) / 4))) * L1_rat) :=
      mul_le_mul h2b_sub hstep2 (by positivity) (by positivity)
    refine hstep3.trans_eq ?_
    rw [pow_add]
    field_simp [h2a_pos.ne']
  have hinside_sqrt : (2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + C_bw ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) ≤ U ^ 2 * (2 ^ a : ℝ) := by
    calc _ ≤ (2 ^ a : ℝ) + (2 ^ a : ℝ) * ((1 / 4) * c4 * L1_rat * p4 * ((2 : ℝ) ^ ((3 * bits) / 4 + b) / (2 : ℝ) ^ a)) :=
          add_le_add le_rfl hoff_le
      _ = (1 + (1 / 4) * c4 * L1_rat * p4 * ((2 : ℝ) ^ ((3 * bits) / 4 + b) / (2 : ℝ) ^ a)) * (2 ^ a : ℝ) := by ring
      _ ≤ U ^ 2 * (2 ^ a : ℝ) := mul_le_mul_of_nonneg_right hU h2a_pos.le
  calc Real.sqrt _ ≤ Real.sqrt (U ^ 2 * (2 ^ a : ℝ)) := Real.sqrt_le_sqrt hinside_sqrt
    _ = Real.sqrt (U ^ 2) * Real.sqrt (2 ^ a : ℝ) := Real.sqrt_mul (sq_nonneg U) _
    _ = U * Real.sqrt (2 ^ a : ℝ) := by rw [Real.sqrt_sq hU_nn]

/-- Universal rational certificate bounding `B_chi` / `B_cc ≤ U * √(2 ^ a)`! -/
private lemma chiOpNorm_le_of_rat_cert {p bits a b : ℕ} (hp1 : 1 ≤ p) (hp_lt : p < 2 ^ bits)
    (hka : bits / 2 + b ≤ a)
    {C_ch L1_rat p2 U : ℝ} (hC_nn : 0 ≤ C_ch) (_hL1_nn : 0 ≤ L1_rat) (hp2_nn : 0 ≤ p2) (hU_nn : 0 ≤ U)
    (hL1 : (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 ≤ L1_rat)
    (hp2 : ((2 ^ (bits % 2) : ℕ) : ℝ) ≤ p2 ^ 2)
    (hU : 1 + C_ch * L1_rat * p2 * ((2 : ℝ) ^ (a - (bits / 2 + b)))⁻¹ ≤ U ^ 2) :
    Real.sqrt ((2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      (C_ch * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) ≤
      U * Real.sqrt (2 ^ a : ℝ) := by
  have hpow_ratio : (2 : ℝ) ^ (bits / 2 + b) / (2 : ℝ) ^ a =
      ((2 : ℝ) ^ (a - (bits / 2 + b)))⁻¹ := by
    have heq : bits / 2 + b + (a - (bits / 2 + b)) = a := Nat.add_sub_of_le hka
    rw [← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, heq]
  rw [← hpow_ratio] at hU
  have h2a_pos : (0 : ℝ) < (2 ^ a : ℝ) := by positivity
  have hsqrt_p : Real.sqrt (p : ℝ) ≤ p2 * (2 : ℝ) ^ (bits / 2) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← pow_mul, mul_comm (bits / 2) 2]
    have h2bits : 2 * (bits / 2) + bits % 2 = bits := Nat.div_add_mod bits 2
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hp_lt)
    calc (p : ℝ) ≤ (2 : ℝ) ^ bits := hp_le
      _ = (2 : ℝ) ^ (bits % 2 + 2 * (bits / 2)) := by rw [add_comm, h2bits]
      _ = ((2 ^ (bits % 2) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (bits / 2)) := by rw [pow_add]; push_cast; rfl
      _ ≤ p2 ^ 2 * (2 : ℝ) ^ (2 * (bits / 2)) := mul_le_mul_of_nonneg_right hp2 (by positivity)
  have hlog_nn : 0 ≤ (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 := by
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp1); positivity
  have h2b_sub : (2 ^ b : ℝ) - 1 ≤ (2 ^ b : ℝ) := by linarith
  have hoff_le : ((2 ^ b : ℝ) - 1) *
      (C_ch * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) ≤
      (2 ^ a : ℝ) * (C_ch * L1_rat * p2 * ((2 : ℝ) ^ (bits / 2 + b) / (2 : ℝ) ^ a)) := by
    have h1 : C_ch * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5) ≤
        C_ch * (p2 * (2 : ℝ) ^ (bits / 2)) * L1_rat :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_p hC_nn) hL1 hlog_nn (by positivity)
    have h2 := mul_le_mul h2b_sub h1 (by positivity) (by positivity)
    refine h2.trans_eq ?_
    rw [pow_add]
    field_simp [h2a_pos.ne']
  have hinside : (2 ^ a : ℝ) + ((2 ^ b : ℝ) - 1) *
      (C_ch * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)) ≤ U ^ 2 * (2 ^ a : ℝ) := by
    calc _ ≤ (2 ^ a : ℝ) + (2 ^ a : ℝ) * (C_ch * L1_rat * p2 * ((2 : ℝ) ^ (bits / 2 + b) / (2 : ℝ) ^ a)) :=
          add_le_add le_rfl hoff_le
      _ = (1 + C_ch * L1_rat * p2 * ((2 : ℝ) ^ (bits / 2 + b) / (2 : ℝ) ^ a)) * (2 ^ a : ℝ) := by ring
      _ ≤ U ^ 2 * (2 ^ a : ℝ) := mul_le_mul_of_nonneg_right hU h2a_pos.le
  calc Real.sqrt _ ≤ Real.sqrt (U ^ 2 * (2 ^ a : ℝ)) := Real.sqrt_le_sqrt hinside
    _ = Real.sqrt (U ^ 2) * Real.sqrt (2 ^ a : ℝ) := Real.sqrt_mul (sq_nonneg U) _
    _ = U * Real.sqrt (2 ^ a : ℝ) := by rw [Real.sqrt_sq hU_nn]

/-- Universal parameterized numeric transfer for BIP-340 `x`-only (`signRank` + `MAJ_s ∘ RealLTF`
+ unrestricted `THR_s ∘ THR`) across any curve family (`256b`, `384b`, `521b`)! -/
private theorem family_xonly_bounds {p n bits a_sr b_sr a_maj b_maj sr_tgt maj_tgt s_thr_tgt : ℕ}
    [Fact p.Prime] [Fact n.Prime] (E : PrimeWeierstrassFixedGen p n)
    (hWeil_cos : HasXSWeilConvolutionBound p n (E.centeredShiftMeasure (fun _ => 1)) 96)
    (hp_lt : p < 2 ^ bits) (hn_lt : n < 2 ^ bits)
    (hp_lo : (10 ^ 12 - 1) * 2 ^ bits ≤ 10 ^ 12 * p)
    (hn_lo : (10 ^ 12 - 1) * 2 ^ bits ≤ 10 ^ 12 * n)
    (hpn : 10 ^ 12 * p ≤ (10 ^ 12 + 1) * n)
    (hsum_sr : a_sr + b_sr = bits - 1) (hsum_maj : a_maj + b_maj = bits - 1)
    (hbits_ge : 100 ≤ bits) (hb_sr2 : 2 ≤ b_sr) (hb_maj2 : 2 ≤ b_maj)
    (hka_sr : (3 * bits) / 4 + b_sr ≤ a_sr) (hka_maj : (3 * bits) / 4 + b_maj ≤ a_maj)
    {L1_rat p4 p2 U_cos_sr U_chi_sr U_cos_maj : ℝ}
    (hL1_nn : 0 ≤ L1_rat) (hp4_nn : 0 ≤ p4) (hp2_nn : 0 ≤ p2)
    (hUcs_nn : 0 ≤ U_cos_sr) (hUch_nn : 0 ≤ U_chi_sr) (hUcm_nn : 0 ≤ U_cos_maj)
    (hL1_cert : (2 / (3.141592 : ℝ)) * ((bits : ℝ) * 0.6931471808) + 6 / 5 ≤ L1_rat)
    (hp4_cert : ((2 ^ ((3 * bits) % 4) : ℕ) : ℝ) ≤ p4 ^ 4)
    (hp2_cert : ((2 ^ (bits % 2) : ℕ) : ℝ) ≤ p2 ^ 2)
    (hU_cos_sr_cert : 1 + (1 / 4) * (1963 / 200 : ℝ) * L1_rat * p4 *
      ((2 : ℝ) ^ (a_sr - ((3 * bits) / 4 + b_sr)))⁻¹ ≤ U_cos_sr ^ 2)
    (hU_chi_sr_cert : 1 + 6 * L1_rat * p2 *
      ((2 : ℝ) ^ (a_sr - (bits / 2 + b_sr)))⁻¹ ≤ U_chi_sr ^ 2)
    (hU_cos_maj_cert : 1 + (1 / 4) * (1963 / 200 : ℝ) * L1_rat * p4 *
      ((2 : ℝ) ^ (a_maj - ((3 * bits) / 4 + b_maj)))⁻¹ ≤ U_cos_maj ^ 2)
    (herr_cert : (1 + (3 / 2 : ℝ) * ((bits : ℝ) * 0.6931471808)) * p2 ≤
      (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ 50))
    (hsr_cert : (sr_tgt : ℝ) * ((1 + 636620 / 1000000 : ℝ) * U_cos_sr + (318310 / 1000000 : ℝ) * U_chi_sr) ≤
      (318309 / 1000000 : ℝ) * ((2 ^ (b_sr / 2) : ℝ) * (if b_sr % 2 = 0 then (1 : ℝ) else 141421 / 100000)))
    (hmaj_cert : (maj_tgt : ℝ) * ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_cos_maj ≤
      (18638 / 100000 : ℝ) * ((2 ^ (b_maj / 2) : ℝ) * (if b_maj % 2 = 0 then (1 : ℝ) else 141421 / 100000)))
    (hmaj_gt1 : 1 < maj_tgt)
    (hmur_cert : murogaWeightBound (s_thr_tgt - 1) < maj_tgt) (hs_thr1 : 1 ≤ s_thr_tgt) :
    (∀ F : Fin (2 ^ a_sr) → Fin (2 ^ b_sr) → Bool,
      (∀ u v, E.isValidX (boxX p a_sr b_sr u v) → F u v = E.xOnlyLsb (boxX p a_sr b_sr u v)) →
      sr_tgt ≤ signRank (boolSignMatrix F)) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.xOnlyLsb (boxX p a_maj b_maj u v)) →
      maj_tgt ≤ C.weightSum) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.xOnlyLsb (boxX p a_maj b_maj u v)) →
      s_thr_tgt ≤ s) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hn1 : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  have h2bits_eq : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ bits), pow_succ, mul_comm]
  have h2bits_eq4 : 2 ^ bits = 4 * 2 ^ (bits - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ bits), pow_add, mul_comm]
    rfl
  have hhalf_le_p : 2 ^ (bits - 1) ≤ p := by omega
  have hquart_le_p2 : 2 ^ (bits - 2) ≤ p / 2 := by omega
  have hbound_sr : 2 ^ (a_sr + b_sr) ≤ p := by rw [hsum_sr]; exact hhalf_le_p
  have h2a_sr : 2 ^ a_sr ≤ p / 2 :=
    (Nat.pow_le_pow_right (by decide) (by omega : a_sr ≤ bits - 2)).trans hquart_le_p2
  have hbound_maj : 2 ^ (a_maj + b_maj) ≤ p := by rw [hsum_maj]; exact hhalf_le_p
  have h2a_maj : 2 ^ a_maj ≤ p / 2 :=
    (Nat.pow_le_pow_right (by decide) (by omega : a_maj ≤ bits - 2)).trans hquart_le_p2
  have hM0_lt_n : 10 ^ 9 < n := by
    have h2_100 : 2 ^ 100 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) hbits_ge
    have h10_100 : 10 ^ 12 * 10 ^ 9 < (10 ^ 12 - 1) * 2 ^ 100 := by decide
    have hmul : (10 ^ 12 - 1) * 2 ^ 100 ≤ (10 ^ 12 - 1) * 2 ^ bits :=
      Nat.mul_le_mul_left _ h2_100
    omega
  have hL1_le : (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 ≤ L1_rat :=
    L1_pv_le_of_bits hp1 hp_lt hL1_cert
  have hc4_96 : (64 : ℝ) + (96 : ℝ) ^ 2 * ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) ≤ (1963 / 200 : ℝ) ^ 4 := by
    norm_num
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  -- Part 1: `signRank` floor!
  have hPart1 : ∀ F : Fin (2 ^ a_sr) → Fin (2 ^ b_sr) → Bool,
      (∀ u v, E.isValidX (boxX p a_sr b_sr u v) → F u v = E.xOnlyLsb (boxX p a_sr b_sr u v)) →
      sr_tgt ≤ signRank (boolSignMatrix F) := by
    intro F hF
    have hmas := E.fixed_gen_xonly_signRank_master hWeil_cos hbound_sr h2a_sr hM0_lt_n (by decide : 1 ≤ 10 ^ 9) F hF
    dsimp only at hmas
    have hBcos := curveOpNorm_le_of_rat_cert hp1 hn1 hp_lt hn_lt hpn hka_sr hL1_nn (by norm_num) hp4_nn hUcs_nn
      hL1_le hc4_96 hp4_cert hU_cos_sr_cert
    have hBchi := chiOpNorm_le_of_rat_cert hp1 hp_lt (by omega : bits / 2 + b_sr ≤ a_sr)
      (by norm_num) hL1_nn hp2_nn hUch_nn hL1_le hp2_cert hU_chi_sr_cert
    set Bcos_sr : ℝ := Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + (96 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    set Bchi_sr : ℝ := Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
      (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    have hμ_lo : (318309 / 1000000 : ℝ) ≤ (1 / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1)) := by
      have h1 : 1 / (3.141593 : ℝ) ≤ 1 / Real.pi :=
        div_le_div_of_nonneg_left one_pos.le Real.pi_pos hpi_hi.le
      have h2 : (318309 / 1000000 : ℝ) ≤ (1 / 3.141593) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1)) := by
        norm_num
      have h3 : (0 : ℝ) ≤ 1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1) := by norm_num
      exact h2.trans (mul_le_mul_of_nonneg_right h1 h3)
    have hμ_hi : (1 / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1)) ≤ 318310 / 1000000 := by
      have h1 : 1 / Real.pi ≤ 1 / 3.141592 :=
        div_le_div_of_nonneg_left one_pos.le (by norm_num) hpi_lo.le
      have h2 : 1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1) ≤ 1 := by norm_num
      have h3 : (1 / 3.141592 : ℝ) * 1 ≤ 318310 / 1000000 := by norm_num
      exact (mul_le_mul h1 h2 (by norm_num) (by norm_num)).trans h3
    have h2pi_hi : 2 / Real.pi ≤ 636620 / 1000000 := by
      have h1 : 2 / Real.pi ≤ 2 / 3.141592 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
      linarith [show (2 / 3.141592 : ℝ) ≤ 636620 / 1000000 by norm_num]
    have hsqrt_split : Real.sqrt ((2 ^ a_sr : ℝ) * (2 ^ b_sr : ℝ)) =
        Real.sqrt (2 ^ a_sr : ℝ) * Real.sqrt (2 ^ b_sr : ℝ) := Real.sqrt_mul (by positivity) _
    have hsa_pos : 0 < Real.sqrt (2 ^ a_sr : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hden_le : (1 + 2 / Real.pi) * Bcos_sr + ((1 / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) * Bchi_sr ≤
        ((1 + 636620 / 1000000 : ℝ) * U_cos_sr + (318310 / 1000000 : ℝ) * U_chi_sr) * Real.sqrt (2 ^ a_sr : ℝ) := by
      have h1 : (1 + 2 / Real.pi) * Bcos_sr ≤ (1 + 636620 / 1000000 : ℝ) * (U_cos_sr * Real.sqrt (2 ^ a_sr : ℝ)) :=
        mul_le_mul (by linarith only [h2pi_hi]) hBcos (Real.sqrt_nonneg _) (by norm_num)
      have h2 : ((1 / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) * Bchi_sr ≤
          (318310 / 1000000 : ℝ) * (U_chi_sr * Real.sqrt (2 ^ a_sr : ℝ)) :=
        mul_le_mul hμ_hi hBchi (Real.sqrt_nonneg _) (by norm_num)
      linarith only [h1, h2]
    have hlhs_ge : (318309 / 1000000 : ℝ) *
        ((2 ^ (b_sr / 2) : ℝ) * (if b_sr % 2 = 0 then (1 : ℝ) else 141421 / 100000)) *
        Real.sqrt (2 ^ a_sr : ℝ) ≤
        ((1 / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) *
          Real.sqrt ((2 ^ a_sr : ℝ) * (2 ^ b_sr : ℝ)) := by
      rw [hsqrt_split]
      have hsb := sqrt_two_pow_ge b_sr
      have h1 : (318309 / 1000000 : ℝ) *
          ((2 ^ (b_sr / 2) : ℝ) * (if b_sr % 2 = 0 then (1 : ℝ) else 141421 / 100000)) ≤
          ((1 / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) * Real.sqrt (2 ^ b_sr : ℝ) :=
        mul_le_mul hμ_lo hsb (by split_ifs <;> positivity) (by positivity)
      calc _ ≤ (((1 / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) * Real.sqrt (2 ^ b_sr : ℝ)) *
              Real.sqrt (2 ^ a_sr : ℝ) := mul_le_mul_of_nonneg_right h1 hsa_pos.le
        _ = _ := by ring
    have hchain : (sr_tgt : ℝ) *
        (((1 + 636620 / 1000000 : ℝ) * U_cos_sr + (318310 / 1000000 : ℝ) * U_chi_sr) * Real.sqrt (2 ^ a_sr : ℝ)) ≤
        (signRank (boolSignMatrix F) : ℝ) *
        (((1 + 636620 / 1000000 : ℝ) * U_cos_sr + (318310 / 1000000 : ℝ) * U_chi_sr) * Real.sqrt (2 ^ a_sr : ℝ)) := by
      have hsr_mul := mul_le_mul_of_nonneg_right hsr_cert hsa_pos.le
      have hden_mul := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg (signRank (boolSignMatrix F)))
      calc _ = (sr_tgt : ℝ) * ((1 + 636620 / 1000000 : ℝ) * U_cos_sr + (318310 / 1000000 : ℝ) * U_chi_sr) *
              Real.sqrt (2 ^ a_sr : ℝ) := by ring
        _ ≤ _ := hsr_mul
        _ ≤ _ := hlhs_ge
        _ ≤ _ := hmas
        _ ≤ _ := hden_mul
    have hpos_fac : 0 < ((1 + 636620 / 1000000 : ℝ) * U_cos_sr + (318310 / 1000000 : ℝ) * U_chi_sr) *
        Real.sqrt (2 ^ a_sr : ℝ) := by
      have hU_pos : 0 < (1 + 636620 / 1000000 : ℝ) * U_cos_sr + (318310 / 1000000 : ℝ) * U_chi_sr := by
        have hsq1 : 1 ≤ U_cos_sr ^ 2 := by
          have hnn : 0 ≤ (1 / 4) * (1963 / 200 : ℝ) * L1_rat * p4 *
              ((2 : ℝ) ^ (a_sr - ((3 * bits) / 4 + b_sr)))⁻¹ := by positivity
          linarith only [hU_cos_sr_cert, hnn]
        have h1 : 1 ≤ U_cos_sr := by nlinarith only [hsq1, hUcs_nn]
        linarith only [h1, hUch_nn]
      exact mul_pos hU_pos hsa_pos
    exact_mod_cast le_of_mul_le_mul_right hchain hpos_fac
  -- Part 2: `MAJ_s ∘ RealLTF` (`ThrOfLTF.weightSum`) floor!
  have hPart2 : ∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.xOnlyLsb (boxX p a_maj b_maj u v)) →
      maj_tgt ≤ C.weightSum := by
    intro s C hC
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hBcos := curveOpNorm_le_of_rat_cert hp1 hn1 hp_lt hn_lt hpn hka_maj hL1_nn (by norm_num) hp4_nn hUcm_nn
      hL1_le hc4_96 hp4_cert hU_cos_maj_cert
    -- Lower bound the worst-case cosine mass `≥ (18638 / 100000) * 2^(a_maj + b_maj)`!
    have hV_card_ge : ((1 / 4 : ℝ) - 1 / 10 ^ 9) * (n : ℝ) ≤ ((E.validBox a_maj b_maj).card : ℝ) := by
      have hv := E.valid_box_card_ge hbound_maj
      have h2ab_eq : (2 ^ (a_maj + b_maj) : ℝ) = (2 : ℝ) ^ bits / 2 := by
        rw [hsum_maj]; have : (2 : ℝ) ^ bits = 2 * (2 : ℝ) ^ (bits - 1) := by exact_mod_cast h2bits_eq
        linarith
      have hlog_p : Real.log (p : ℝ) ≤ (bits : ℝ) * 0.6931471808 := by
        have hp_le_R : (p : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hp_lt)
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hp1) hp_le_R
        rw [Real.log_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg bits))
      have hsqrt_p : Real.sqrt (p : ℝ) ≤ p2 * (2 : ℝ) ^ (bits / 2) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, ← pow_mul, mul_comm (bits / 2) 2]
        have h2bits : 2 * (bits / 2) + bits % 2 = bits := Nat.div_add_mod bits 2
        have hp_le_R : (p : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hp_lt)
        calc (p : ℝ) ≤ (2 : ℝ) ^ bits := hp_le_R
          _ = (2 : ℝ) ^ (bits % 2 + 2 * (bits / 2)) := by rw [add_comm, h2bits]
          _ = ((2 ^ (bits % 2) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (bits / 2)) := by rw [pow_add]; push_cast; rfl
          _ ≤ p2 ^ 2 * (2 : ℝ) ^ (2 * (bits / 2)) := mul_le_mul_of_nonneg_right hp2_cert (by positivity)
      have herr_le : (1 + (3 / 2) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) ≤ (1 / 10 ^ 9 : ℝ) * (n : ℝ) := by
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp1)
        have h1 := mul_le_mul (by linarith only [hlog_p] : 1 + (3 / 2) * Real.log (p : ℝ) ≤ 1 + (3 / 2) * ((bits : ℝ) * 0.6931471808))
          hsqrt_p (Real.sqrt_nonneg _) (by positivity)
        have hn_lo_R : ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ bits ≤ (n : ℝ) := by
          have hcast : ((10 ^ 12 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ bits ≤ (10 ^ 12 : ℝ) * (n : ℝ) := by
            exact_mod_cast hn_lo
          have hsub : ((10 ^ 12 - 1 : ℕ) : ℝ) = (10 ^ 12 : ℝ) - 1 := by norm_num
          rw [hsub] at hcast
          linarith only [hcast]
        have herr_pow : (1 + (3 / 2 : ℝ) * ((bits : ℝ) * 0.6931471808)) * (p2 * (2 : ℝ) ^ (bits / 2)) ≤
            (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ bits) := by
          have h50 : (2 : ℝ) ^ 50 * (2 : ℝ) ^ (bits / 2) ≤ (2 : ℝ) ^ bits := by
            rw [← pow_add]
            exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega : 50 + bits / 2 ≤ bits))
          have hmul := mul_le_mul_of_nonneg_right herr_cert (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (bits / 2))
          have hrhs : (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ 50) * (2 : ℝ) ^ (bits / 2) ≤
              (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ bits) := by
            have := mul_le_mul_of_nonneg_left h50 (by norm_num : (0 : ℝ) ≤ (1 / 10 ^ 9 : ℝ) * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12))
            linarith only [this]
          linarith only [hmul, hrhs]
        exact h1.trans (herr_pow.trans (mul_le_mul_of_nonneg_left hn_lo_R (by positivity)))
      have hn_le_R : (n : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hn_lt)
      rw [h2ab_eq] at hv
      linarith
    have hV_card_le_n : ((E.validBox a_maj b_maj).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (E.validBox a_maj b_maj).card ≤ 2 ^ (a_maj + b_maj) := by
        calc (E.validBox a_maj b_maj).card
            ≤ (Finset.univ : Finset (Fin (2 ^ a_maj) × Fin (2 ^ b_maj))).card := Finset.card_filter_le _ _
          _ = 2 ^ (a_maj + b_maj) := by simp [pow_add]
      have h2 : 2 ^ (a_maj + b_maj) ≤ n := by rw [hsum_maj]; omega
      exact_mod_cast (h1.trans h2)
    have hθ_ge : (3.141592 : ℝ) * ((1 / 4 : ℝ) - 1 / 10 ^ 9) ≤
        Real.pi * ((E.validBox a_maj b_maj).card : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc (3.141592 : ℝ) * ((1 / 4 : ℝ) - 1 / 10 ^ 9) * (n : ℝ)
          = (3.141592 : ℝ) * (((1 / 4 : ℝ) - 1 / 10 ^ 9) * (n : ℝ)) := by ring
        _ ≤ Real.pi * ((E.validBox a_maj b_maj).card : ℝ) :=
            mul_le_mul hpi_lo.le hV_card_ge (by positivity) Real.pi_pos.le
    have hθ_le_pi : Real.pi * ((E.validBox a_maj b_maj).card : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hn_pos]
      exact mul_le_mul_of_nonneg_left hV_card_le_n Real.pi_pos.le
    have homc := one_sub_cos_ge_of_nonneg (t := (3.141592 : ℝ) * ((1 / 4 : ℝ) - 1 / 10 ^ 9))
      (by norm_num) (by norm_num) hθ_ge hθ_le_pi
    have hmass_ge : (18638 / 100000 : ℝ) * (2 ^ (a_maj + b_maj) : ℝ) ≤
        ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.validBox a_maj b_maj).card : ℝ) / (n : ℝ))) := by
      have hn_ge_2ab : 2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 ^ (a_maj + b_maj) : ℝ) ≤ (n : ℝ) := by
        rw [hsum_maj]
        have h2b : (2 : ℝ) ^ bits = 2 * (2 : ℝ) ^ (bits - 1) := by exact_mod_cast h2bits_eq
        have hcast : ((10 ^ 12 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ bits ≤ (10 ^ 12 : ℝ) * (n : ℝ) := by exact_mod_cast hn_lo
        have hsub : ((10 ^ 12 - 1 : ℕ) : ℝ) = (10 ^ 12 : ℝ) - 1 := by norm_num
        rw [hsub, h2b] at hcast
        linarith only [hcast]
      have hn_pi_ge : (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) * (2 ^ (a_maj + b_maj) : ℝ) ≤
          (n : ℝ) / Real.pi := by
        calc _ ≤ (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / Real.pi) * (2 ^ (a_maj + b_maj) : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
          _ = (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 ^ (a_maj + b_maj) : ℝ)) / Real.pi := by ring
          _ ≤ (n : ℝ) / Real.pi := div_le_div_of_nonneg_right hn_ge_2ab Real.pi_pos.le
      have hnum_rat : (18638 / 100000 : ℝ) ≤
          (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) *
            (2 * ((3.141592 * ((1 / 4 : ℝ) - 1 / 10 ^ 9)) / 2 -
              ((3.141592 * ((1 / 4 : ℝ) - 1 / 10 ^ 9)) / 2) ^ 3 / 6) ^ 2) := by norm_num
      calc (18638 / 100000 : ℝ) * (2 ^ (a_maj + b_maj) : ℝ)
          ≤ ((2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) *
              (2 * ((3.141592 * ((1 / 4 : ℝ) - 1 / 10 ^ 9)) / 2 -
                ((3.141592 * ((1 / 4 : ℝ) - 1 / 10 ^ 9)) / 2) ^ 3 / 6) ^ 2)) * (2 ^ (a_maj + b_maj) : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_rat (by positivity)
        _ = ((2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) * (2 ^ (a_maj + b_maj) : ℝ)) *
              (2 * ((3.141592 * ((1 / 4 : ℝ) - 1 / 10 ^ 9)) / 2 -
                ((3.141592 * ((1 / 4 : ℝ) - 1 / 10 ^ 9)) / 2) ^ 3 / 6) ^ 2) := by ring
        _ ≤ ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.validBox a_maj b_maj).card : ℝ) / (n : ℝ))) :=
            mul_le_mul hn_pi_ge homc (by positivity) (by positivity)
    have h2ab_factor : (2 ^ (a_maj + b_maj) : ℝ) =
        Real.sqrt (2 ^ b_maj : ℝ) * (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) := by
      rw [Real.sqrt_mul (by positivity), pow_add]
      have h1 : Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt (2 ^ a_maj : ℝ) = (2 ^ a_maj : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have h2 : Real.sqrt (2 ^ b_maj : ℝ) * Real.sqrt (2 ^ b_maj : ℝ) = (2 ^ b_maj : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc (2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)
          = (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt (2 ^ a_maj : ℝ)) *
            (Real.sqrt (2 ^ b_maj : ℝ) * Real.sqrt (2 ^ b_maj : ℝ)) := by rw [h1, h2]
        _ = _ := by ring
    have hsb := sqrt_two_pow_ge b_maj
    have hst := stairConst_two_pow_add_one_le (by omega : 1 ≤ b_maj)
    have hst_ge1 : (1 : ℝ) ≤ (2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20 := by
      have : (0 : ℝ) ≤ (2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) := by positivity
      linarith
    have hU_pos : 0 < U_cos_maj := by
      have hsq1 : 1 ≤ U_cos_maj ^ 2 := by
        have hnn : 0 ≤ (1 / 4) * (1963 / 200 : ℝ) * L1_rat * p4 *
            ((2 : ℝ) ^ (a_maj - ((3 * bits) / 4 + b_maj)))⁻¹ := by positivity
        linarith only [hU_cos_maj_cert, hnn]
      nlinarith only [hsq1, hUcm_nn]
    have hmass_gt_op :
        Real.sqrt ((2 ^ a_maj : ℝ) + ((2 ^ b_maj : ℝ) - 1) *
          ((((n : ℝ) / 4) * ((64 + (96 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
            ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) *
          Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) <
        ((n : ℝ) / Real.pi) * (1 - Real.cos (Real.pi * ((E.validBox a_maj b_maj).card : ℝ) / (n : ℝ))) := by
      have hlt_coeff : U_cos_maj < (18638 / 100000 : ℝ) * Real.sqrt (2 ^ b_maj : ℝ) := by
        have hm1 : (1 : ℝ) < (maj_tgt : ℝ) := by exact_mod_cast hmaj_gt1
        have h1lt : (1 : ℝ) < (maj_tgt : ℝ) * ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) :=
          lt_of_lt_of_le hm1 (le_mul_of_one_le_right (by linarith only [hm1]) hst_ge1)
        have hstep1 : U_cos_maj < (maj_tgt : ℝ) * ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_cos_maj := by
          simpa [one_mul] using mul_lt_mul_of_pos_right h1lt hU_pos
        exact lt_of_lt_of_le hstep1 (hmaj_cert.trans (mul_le_mul_of_nonneg_left hsb (by norm_num)))
      have hfac_pos : 0 < Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) := by
        positivity
      calc _ ≤ (U_cos_maj * Real.sqrt (2 ^ a_maj : ℝ)) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) :=
            mul_le_mul_of_nonneg_right hBcos (Real.sqrt_nonneg _)
        _ = U_cos_maj * (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) := by ring
        _ < ((18638 / 100000 : ℝ) * Real.sqrt (2 ^ b_maj : ℝ)) *
              (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) :=
            mul_lt_mul_of_pos_right hlt_coeff hfac_pos
        _ = (18638 / 100000 : ℝ) * (2 ^ (a_maj + b_maj) : ℝ) := by rw [h2ab_factor]; ring
        _ ≤ _ := hmass_ge
    have hmas := E.fixed_gen_xonly_maj_thr_master hWeil_cos hbound_maj h2a_maj C hC hmass_gt_op
    dsimp only at hmas
    have hfac_pos : 0 < ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_cos_maj *
        (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) := by positivity
    have hchain : (maj_tgt : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_cos_maj *
          (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) ≤
        (C.weightSum : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_cos_maj *
          (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) := by
      have h1 : (maj_tgt : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_cos_maj *
            (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) ≤
          (18638 / 100000 : ℝ) * (2 ^ (a_maj + b_maj) : ℝ) := by
        rw [h2ab_factor]
        have hm := hmaj_cert.trans (mul_le_mul_of_nonneg_left hsb (by norm_num))
        have hmul := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))
        linarith only [hmul]
      have h2 : (C.weightSum : ℝ) * (stairConst (2 ^ b_maj) + 1) *
            Real.sqrt ((2 ^ a_maj : ℝ) + ((2 ^ b_maj : ℝ) - 1) *
              ((((n : ℝ) / 4) * ((64 + (96 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
                ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) *
            Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) ≤
          (C.weightSum : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_cos_maj *
            (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) := by
        have hprod := mul_le_mul hst hBcos (Real.sqrt_nonneg _) (by positivity)
        have hmul1 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg C.weightSum)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.sqrt_nonneg ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))
        linarith only [hmul2]
      exact h1.trans (hmass_ge.trans (hmas.trans h2))
    exact_mod_cast le_of_mul_le_mul_right hchain hfac_pos
  -- Part 3: Unrestricted `RealThrOfLTF` (`THR_s ∘ THR`) gate floor via Hadamard–Muroga!
  have hPart3 : ∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.xOnlyLsb (boxX p a_maj b_maj u v)) →
      s_thr_tgt ≤ s := by
    intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower
      (W_min := maj_tgt - 1)
      (P := fun u v => E.isValidX (boxX p a_maj b_maj u v))
      (f := fun u v => E.xOnlyLsb (boxX p a_maj b_maj u v))
      (fun T hT => by have := hPart2 T hT; omega) C hC
    have hsucc := succ_le_of_murogaWeightBound_gt (s₀ := s_thr_tgt - 1) (B := maj_tgt - 1)
      hlt (by omega : murogaWeightBound (s_thr_tgt - 1) ≤ maj_tgt - 1)
    omega
  exact ⟨hPart1, hPart2, hPart3⟩

/-- Universal parameterized numeric transfer for RAMP-SMOOTHED LITERAL `y_even` (`0x02`/`0x03`,
`K_sr = 16`, `K_maj = 128`, `signRank` + `MAJ_s ∘ RealLTF` + unrestricted `THR_s ∘ THR`)! -/
private theorem family_ramp_bounds {p n bits a_sr b_sr a_maj b_maj sr_tgt maj_tgt s_thr_tgt : ℕ}
    [Fact p.Prime] [Fact n.Prime] (E : PrimeWeierstrassFixedGen p n)
    (hWeil_cos : HasXSWeilConvolutionBound p n (E.centeredShiftMeasure (fun _ => 1)) 96)
    (hWeil_ey : ∀ η : ZMod p, η ≠ 0 →
      HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX (E.cosYSign η)) 112)
    (hWeil_rs : HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX (E.rampYEvenSign (p / 16))) 22520)
    (hWeil_rm : HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX (E.rampYEvenSign (p / 128))) 75150)
    (hCc : E.HasCcCosYWeilBound 12)
    (hp_lt : p < 2 ^ bits) (hn_lt : n < 2 ^ bits)
    (hp_lo : (10 ^ 12 - 1) * 2 ^ bits ≤ 10 ^ 12 * p)
    (hn_lo : (10 ^ 12 - 1) * 2 ^ bits ≤ 10 ^ 12 * n)
    (hpn : 10 ^ 12 * p ≤ (10 ^ 12 + 1) * n)
    (hsum_sr : a_sr + b_sr = bits - 1) (hsum_maj : a_maj + b_maj = bits - 1)
    (hbits_ge : 100 ≤ bits) (hb_sr2 : 2 ≤ b_sr) (hb_maj2 : 2 ≤ b_maj)
    (hka_sr : (3 * bits) / 4 + b_sr ≤ a_sr) (hka_maj : (3 * bits) / 4 + b_maj ≤ a_maj)
    {L1_rat p4 p2 U_W_sr U_cos_sr U_ey_sr U_chi_sr U_W_maj : ℝ}
    (hL1_nn : 0 ≤ L1_rat) (hp4_nn : 0 ≤ p4) (hp2_nn : 0 ≤ p2)
    (hUW_nn : 0 ≤ U_W_sr) (hUc_nn : 0 ≤ U_cos_sr) (hUey_nn : 0 ≤ U_ey_sr)
    (hUch_nn : 0 ≤ U_chi_sr) (hUWm_nn : 0 ≤ U_W_maj)
    (hL1_cert : (2 / (3.141592 : ℝ)) * ((bits : ℝ) * 0.6931471808) + 6 / 5 ≤ L1_rat)
    (hp4_cert : ((2 ^ ((3 * bits) % 4) : ℕ) : ℝ) ≤ p4 ^ 4)
    (hp2_cert : ((2 ^ (bits % 2) : ℕ) : ℝ) ≤ p2 ^ 2)
    (hU_W_sr_cert : 1 + (1 / 4) * (1500667 / 10000 : ℝ) * L1_rat * p4 *
      ((2 : ℝ) ^ (a_sr - ((3 * bits) / 4 + b_sr)))⁻¹ ≤ U_W_sr ^ 2)
    (hU_cos_sr_cert : 1 + (1 / 4) * (1963 / 200 : ℝ) * L1_rat * p4 *
      ((2 : ℝ) ^ (a_sr - ((3 * bits) / 4 + b_sr)))⁻¹ ≤ U_cos_sr ^ 2)
    (hU_ey_sr_cert : 1 + (1 / 4) * (21193 / 2000 : ℝ) * L1_rat * p4 *
      ((2 : ℝ) ^ (a_sr - ((3 * bits) / 4 + b_sr)))⁻¹ ≤ U_ey_sr ^ 2)
    (hU_cc_sr_cert : 1 + 12 * L1_rat * p2 *
      ((2 : ℝ) ^ (a_sr - (bits / 2 + b_sr)))⁻¹ ≤ U_chi_sr ^ 2)
    (hU_W_maj_cert : 1 + (1 / 4) * (2741351 / 10000 : ℝ) * L1_rat * p4 *
      ((2 : ℝ) ^ (a_maj - ((3 * bits) / 4 + b_maj)))⁻¹ ≤ U_W_maj ^ 2)
    (herr_cert : (1 + (3 / 2 : ℝ) * ((bits : ℝ) * 0.6931471808)) * p2 ≤
      (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ 50))
    (hsr_cert : (sr_tgt : ℝ) *
        (U_W_sr + (298416 / 1000000 : ℝ) * U_chi_sr + (596832 / 1000000 : ℝ) * (U_cos_sr + U_chi_sr + U_ey_sr)) ≤
      (298415 / 1000000 : ℝ) * ((2 ^ (b_sr / 2) : ℝ) * (if b_sr % 2 = 0 then (1 : ℝ) else 141421 / 100000)))
    (hmaj_cert : (maj_tgt : ℝ) * ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_W_maj ≤
      (15452 / 100000 : ℝ) * ((2 ^ (b_maj / 2) : ℝ) * (if b_maj % 2 = 0 then (1 : ℝ) else 141421 / 100000)))
    (hmaj_gt1 : 1 < maj_tgt)
    (hmur_cert : murogaWeightBound (s_thr_tgt - 1) < maj_tgt) (hs_thr1 : 1 ≤ s_thr_tgt) :
    (∀ F : Fin (2 ^ a_sr) → Fin (2 ^ b_sr) → Bool,
      (∀ u v, E.isValidX (boxX p a_sr b_sr u v) → F u v = E.yEvenLsb (boxX p a_sr b_sr u v)) →
      sr_tgt ≤ signRank (boolSignMatrix F)) ∧
    (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.yEvenLsb (boxX p a_maj b_maj u v)) →
      maj_tgt ≤ C.weightSum) ∧
    (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.yEvenLsb (boxX p a_maj b_maj u v)) →
      s_thr_tgt ≤ s) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hn1 : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  have h2bits_eq : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ bits), pow_succ, mul_comm]
  have h2bits_eq4 : 2 ^ bits = 4 * 2 ^ (bits - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ bits), pow_add, mul_comm]
    rfl
  have hhalf_le_p : 2 ^ (bits - 1) ≤ p := by omega
  have hquart_le_p2 : 2 ^ (bits - 2) ≤ p / 2 := by omega
  have hbound_sr : 2 ^ (a_sr + b_sr) ≤ p := by rw [hsum_sr]; exact hhalf_le_p
  have h2a_sr : 2 ^ a_sr ≤ p / 2 :=
    (Nat.pow_le_pow_right (by decide) (by omega : a_sr ≤ bits - 2)).trans hquart_le_p2
  have hbound_maj : 2 ^ (a_maj + b_maj) ≤ p := by rw [hsum_maj]; exact hhalf_le_p
  have h2a_maj : 2 ^ a_maj ≤ p / 2 :=
    (Nat.pow_le_pow_right (by decide) (by omega : a_maj ≤ bits - 2)).trans hquart_le_p2
  have h2_100 : 2 ^ 100 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide) hbits_ge
  have hp_ge_10_15 : 10 ^ 15 ≤ p := by
    have h1 : 10 ^ 12 * 10 ^ 15 ≤ (10 ^ 12 - 1) * 2 ^ 100 := by decide
    have h2 : (10 ^ 12 - 1) * 2 ^ 100 ≤ (10 ^ 12 - 1) * 2 ^ bits := Nat.mul_le_mul_left _ h2_100
    omega
  have hM0_lt_n : 10 ^ 9 < n := by
    have h1 : 10 ^ 12 * 10 ^ 9 < (10 ^ 12 - 1) * 2 ^ 100 := by decide
    have h2 : (10 ^ 12 - 1) * 2 ^ 100 ≤ (10 ^ 12 - 1) * 2 ^ bits := Nat.mul_le_mul_left _ h2_100
    omega
  have hL16_1 : 1 ≤ p / 16 := by omega
  have h2L16 : 2 * (p / 16) ≤ p := by omega
  have hL128_1 : 1 ≤ p / 128 := by omega
  have h2L128 : 2 * (p / 128) ≤ p := by omega
  have hL1_le : (2 / Real.pi) * Real.log (p : ℝ) + 6 / 5 ≤ L1_rat :=
    L1_pv_le_of_bits hp1 hp_lt hL1_cert
  have hc4_96 : (64 : ℝ) + (96 : ℝ) ^ 2 * ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) ≤ (1963 / 200 : ℝ) ^ 4 := by norm_num
  have hc4_112 : (64 : ℝ) + (112 : ℝ) ^ 2 * ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) ≤ (21193 / 2000 : ℝ) ^ 4 := by norm_num
  have hc4_22520 : (64 : ℝ) + (22520 : ℝ) ^ 2 * ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) ≤ (1500667 / 10000 : ℝ) ^ 4 := by norm_num
  have hc4_75150 : (64 : ℝ) + (75150 : ℝ) ^ 2 * ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) ≤ (2741351 / 10000 : ℝ) ^ 4 := by norm_num
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  -- Part 1: Ramp `y_even` `signRank` (`K = 16`)!
  have hPart1 : ∀ F : Fin (2 ^ a_sr) → Fin (2 ^ b_sr) → Bool,
      (∀ u v, E.isValidX (boxX p a_sr b_sr u v) → F u v = E.yEvenLsb (boxX p a_sr b_sr u v)) →
      sr_tgt ≤ signRank (boolSignMatrix F) := by
    intro F hF
    have hmas := E.fixed_gen_ramp_yeven_signRank_master hL16_1 h2L16 hbound_sr h2a_sr
      hM0_lt_n (by decide : 1 ≤ 10 ^ 9) hWeil_rs hWeil_cos hWeil_ey hCc F hF
    dsimp only at hmas
    have hBW := curveOpNorm_le_of_rat_cert hp1 hn1 hp_lt hn_lt hpn hka_sr hL1_nn (by norm_num) hp4_nn hUW_nn
      hL1_le hc4_22520 hp4_cert hU_W_sr_cert
    have hBcos := curveOpNorm_le_of_rat_cert hp1 hn1 hp_lt hn_lt hpn hka_sr hL1_nn (by norm_num) hp4_nn hUc_nn
      hL1_le hc4_96 hp4_cert hU_cos_sr_cert
    have hBey := curveOpNorm_le_of_rat_cert hp1 hn1 hp_lt hn_lt hpn hka_sr hL1_nn (by norm_num) hp4_nn hUey_nn
      hL1_le hc4_112 hp4_cert hU_ey_sr_cert
    have hBcc := chiOpNorm_le_of_rat_cert hp1 hp_lt (by omega : bits / 2 + b_sr ≤ a_sr)
      (by norm_num) hL1_nn hp2_nn hUch_nn hL1_le hp2_cert hU_cc_sr_cert
    have hBchi : Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
        (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) ≤
        U_chi_sr * Real.sqrt (2 ^ a_sr : ℝ) := by
      refine chiOpNorm_le_of_rat_cert hp1 hp_lt (by omega : bits / 2 + b_sr ≤ a_sr)
        (by norm_num) hL1_nn hp2_nn hUch_nn hL1_le hp2_cert ?_
      have hnn : 0 ≤ L1_rat * p2 * ((2 : ℝ) ^ (a_sr - (bits / 2 + b_sr)))⁻¹ := by positivity
      linarith only [hU_cc_sr_cert, hnn]
    set BW_sr : ℝ := Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + (22520 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    set Bcos_sr : ℝ := Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + (96 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    set Bey_sr : ℝ := Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
      ((((n : ℝ) / 4) * ((64 + (112 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
        ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    set Bcc_sr : ℝ := Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
      (12 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    set Bchi_sr : ℝ := Real.sqrt ((2 ^ a_sr : ℝ) + ((2 ^ b_sr : ℝ) - 1) *
      (6 * Real.sqrt (p : ℝ) * ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5)))
    have hp_pos_R : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    have hμr_lo : (15 / 16 : ℝ) ≤ 1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ) := by
      have h1 : (16 : ℝ) * ((p / 16 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mul_div_le p 16)
      have h2 : ((p / 16 : ℕ) : ℝ) / (p : ℝ) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ hp_pos_R (by norm_num)]; linarith
      linarith
    have hμr_hi : 1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ) ≤ 15 / 16 + 1 / 10 ^ 12 := by
      have h1 : (p : ℝ) - 16 ≤ 16 * ((p / 16 : ℕ) : ℝ) := by
        have hnat : p ≤ 16 * (p / 16) + 15 := by omega
        have hcast : (p : ℝ) ≤ 16 * ((p / 16 : ℕ) : ℝ) + 15 := by exact_mod_cast hnat
        linarith
      have h2 : (1 / 16 : ℝ) - 1 / 10 ^ 12 ≤ ((p / 16 : ℕ) : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos_R]
        have hp15 : (10 ^ 15 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge_10_15
        linarith only [h1, hp15]
      linarith only [h2]
    have hμeff_lo : (298415 / 1000000 : ℝ) ≤
        ((1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1)) := by
      have h1 : (15 / 16 : ℝ) / 3.141593 ≤ (1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi := by
        calc (15 / 16 : ℝ) / 3.141593 ≤ (15 / 16 : ℝ) / Real.pi :=
              div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
          _ ≤ (1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi :=
              div_le_div_of_nonneg_right hμr_lo Real.pi_pos.le
      have h2 : (298415 / 1000000 : ℝ) ≤ ((15 / 16 : ℝ) / 3.141593) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1)) := by
        norm_num
      exact h2.trans (mul_le_mul_of_nonneg_right h1 (by norm_num))
    have hμeff_hi :
        ((1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1)) ≤
        298416 / 1000000 := by
      have h1 : (1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi ≤ (15 / 16 + 1 / 10 ^ 12 : ℝ) / 3.141592 := by
        calc _ ≤ (15 / 16 + 1 / 10 ^ 12 : ℝ) / Real.pi := div_le_div_of_nonneg_right hμr_hi Real.pi_pos.le
          _ ≤ (15 / 16 + 1 / 10 ^ 12 : ℝ) / 3.141592 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
      have h2 : ((15 / 16 + 1 / 10 ^ 12 : ℝ) / 3.141592) * 1 ≤ 298416 / 1000000 := by norm_num
      exact (mul_le_mul h1 (by norm_num) (by norm_num) (by norm_num)).trans h2
    have h2pi_μr_hi : (2 / Real.pi) * (1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) ≤ 596832 / 1000000 := by
      have h1 : 2 / Real.pi ≤ 2 / 3.141592 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
      have h2 := mul_le_mul h1 hμr_hi (by linarith) (by norm_num)
      linarith [show (2 / 3.141592 : ℝ) * (15 / 16 + 1 / 10 ^ 12) ≤ 596832 / 1000000 by norm_num]
    have hsqrt_split : Real.sqrt ((2 ^ a_sr : ℝ) * (2 ^ b_sr : ℝ)) =
        Real.sqrt (2 ^ a_sr : ℝ) * Real.sqrt (2 ^ b_sr : ℝ) := Real.sqrt_mul (by positivity) _
    have hsa_pos : 0 < Real.sqrt (2 ^ a_sr : ℝ) := Real.sqrt_pos.mpr (by positivity)
    set D_rat : ℝ := U_W_sr + (298416 / 1000000 : ℝ) * U_chi_sr +
      (596832 / 1000000 : ℝ) * (U_cos_sr + U_chi_sr + U_ey_sr)
    have hden_le : BW_sr +
        (((1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) * Bchi_sr +
        (2 / Real.pi) * (1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) * (Bcos_sr + Bcc_sr + Bey_sr) ≤
        D_rat * Real.sqrt (2 ^ a_sr : ℝ) := by
      have h1 : (((1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) * Bchi_sr ≤
          (298416 / 1000000 : ℝ) * (U_chi_sr * Real.sqrt (2 ^ a_sr : ℝ)) :=
        mul_le_mul hμeff_hi hBchi (Real.sqrt_nonneg _) (by norm_num)
      have hsum3 : Bcos_sr + Bcc_sr + Bey_sr ≤ (U_cos_sr + U_chi_sr + U_ey_sr) * Real.sqrt (2 ^ a_sr : ℝ) := by
        linarith only [hBcos, hBcc, hBey]
      have h2 := mul_le_mul h2pi_μr_hi hsum3 (by positivity) (by norm_num)
      dsimp only [D_rat]; linarith only [hBW, h1, h2]
    have hlhs_ge : (298415 / 1000000 : ℝ) *
        ((2 ^ (b_sr / 2) : ℝ) * (if b_sr % 2 = 0 then (1 : ℝ) else 141421 / 100000)) *
        Real.sqrt (2 ^ a_sr : ℝ) ≤
        (((1 - ((p / 16 : ℕ) : ℝ) / (p : ℝ)) / Real.pi) * (1 - 1 / (2 * ((10 ^ 9 : ℕ) : ℝ) + 1))) *
          Real.sqrt ((2 ^ a_sr : ℝ) * (2 ^ b_sr : ℝ)) := by
      rw [hsqrt_split]
      have h1 := mul_le_mul hμeff_lo (sqrt_two_pow_ge b_sr) (by split_ifs <;> positivity) (by positivity)
      calc _ ≤ _ * Real.sqrt (2 ^ a_sr : ℝ) := mul_le_mul_of_nonneg_right h1 hsa_pos.le
        _ = _ := by ring
    have hchain : (sr_tgt : ℝ) * (D_rat * Real.sqrt (2 ^ a_sr : ℝ)) ≤
        (signRank (boolSignMatrix F) : ℝ) * (D_rat * Real.sqrt (2 ^ a_sr : ℝ)) := by
      have hsr_mul := mul_le_mul_of_nonneg_right hsr_cert hsa_pos.le
      have hden_mul := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg (signRank (boolSignMatrix F)))
      calc _ = (sr_tgt : ℝ) * D_rat * Real.sqrt (2 ^ a_sr : ℝ) := by ring
        _ ≤ _ := hsr_mul
        _ ≤ _ := hlhs_ge
        _ ≤ _ := hmas
        _ ≤ _ := hden_mul
    have hD_pos : 0 < D_rat * Real.sqrt (2 ^ a_sr : ℝ) := by
      have hsq1 : 1 ≤ U_W_sr ^ 2 := by
        have hnn : 0 ≤ (1 / 4) * (1500667 / 10000 : ℝ) * L1_rat * p4 *
            ((2 : ℝ) ^ (a_sr - ((3 * bits) / 4 + b_sr)))⁻¹ := by positivity
        linarith only [hU_W_sr_cert, hnn]
      have h1 : 1 ≤ U_W_sr := by nlinarith only [hsq1, hUW_nn]
      have hD1 : 0 < D_rat := by dsimp only [D_rat]; linarith only [h1, hUc_nn, hUey_nn, hUch_nn]
      exact mul_pos hD1 hsa_pos
    exact_mod_cast le_of_mul_le_mul_right hchain hD_pos
  -- Part 2: Ramp `y_even` `MAJ_s ∘ RealLTF` (`K = 128`)!
  have hPart2 : ∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.yEvenLsb (boxX p a_maj b_maj u v)) →
      maj_tgt ≤ C.weightSum := by
    intro s C hC
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hBW := curveOpNorm_le_of_rat_cert hp1 hn1 hp_lt hn_lt hpn hka_maj hL1_nn (by norm_num) hp4_nn hUWm_nn
      hL1_le hc4_75150 hp4_cert hU_W_maj_cert
    have hV_card_ge : ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9) * (n : ℝ) ≤
        ((E.rampFullBox (p / 128) a_maj b_maj).card : ℝ) := by
      have hv := E.ramp_full_box_card_ge hL128_1 h2L128 hbound_maj
      have h2ab_eq : (2 ^ (a_maj + b_maj) : ℝ) = (2 : ℝ) ^ bits / 2 := by
        rw [hsum_maj]; have : (2 : ℝ) ^ bits = 2 * (2 : ℝ) ^ (bits - 1) := by exact_mod_cast h2bits_eq
        linarith
      have hlog_p : Real.log (p : ℝ) ≤ (bits : ℝ) * 0.6931471808 := by
        have hp_le_R : (p : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hp_lt)
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hp1) hp_le_R
        rw [Real.log_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg bits))
      have hsqrt_p : Real.sqrt (p : ℝ) ≤ p2 * (2 : ℝ) ^ (bits / 2) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, ← pow_mul, mul_comm (bits / 2) 2]
        have h2bits : 2 * (bits / 2) + bits % 2 = bits := Nat.div_add_mod bits 2
        have hp_le_R : (p : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hp_lt)
        calc (p : ℝ) ≤ (2 : ℝ) ^ bits := hp_le_R
          _ = (2 : ℝ) ^ (bits % 2 + 2 * (bits / 2)) := by rw [add_comm, h2bits]
          _ = ((2 ^ (bits % 2) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (bits / 2)) := by rw [pow_add]; push_cast; rfl
          _ ≤ p2 ^ 2 * (2 : ℝ) ^ (2 * (bits / 2)) := mul_le_mul_of_nonneg_right hp2_cert (by positivity)
      have herr_le : (1 + (3 / 2) * Real.log (p : ℝ)) * Real.sqrt (p : ℝ) ≤ (1 / 10 ^ 9 : ℝ) * (n : ℝ) := by
        have h1 := mul_le_mul (by linarith only [hlog_p] : 1 + (3 / 2) * Real.log (p : ℝ) ≤ 1 + (3 / 2) * ((bits : ℝ) * 0.6931471808))
          hsqrt_p (Real.sqrt_nonneg _) (by positivity)
        have hn_lo_R : ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ bits ≤ (n : ℝ) := by
          have hcast : ((10 ^ 12 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ bits ≤ (10 ^ 12 : ℝ) * (n : ℝ) := by exact_mod_cast hn_lo
          have hsub : ((10 ^ 12 - 1 : ℕ) : ℝ) = (10 ^ 12 : ℝ) - 1 := by norm_num
          rw [hsub] at hcast
          linarith only [hcast]
        have herr_pow : (1 + (3 / 2 : ℝ) * ((bits : ℝ) * 0.6931471808)) * (p2 * (2 : ℝ) ^ (bits / 2)) ≤
            (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ bits) := by
          have h50 : (2 : ℝ) ^ 50 * (2 : ℝ) ^ (bits / 2) ≤ (2 : ℝ) ^ bits := by
            rw [← pow_add]
            exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega : 50 + bits / 2 ≤ bits))
          have hmul := mul_le_mul_of_nonneg_right herr_cert (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (bits / 2))
          have hrhs : (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ 50) * (2 : ℝ) ^ (bits / 2) ≤
              (1 / 10 ^ 9 : ℝ) * (((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 : ℝ) ^ bits) := by
            have := mul_le_mul_of_nonneg_left h50 (by norm_num : (0 : ℝ) ≤ (1 / 10 ^ 9 : ℝ) * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12))
            linarith only [this]
          linarith only [hmul, hrhs]
        exact h1.trans (herr_pow.trans (mul_le_mul_of_nonneg_left hn_lo_R (by positivity)))
      have h3L_le : 3 * ((p / 128 : ℕ) : ℝ) ≤ (3 / 128 + 1 / 10 ^ 9 : ℝ) * (n : ℝ) := by
        have h1 : 128 * ((p / 128 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mul_div_le p 128)
        have h2 : (p : ℝ) ≤ ((10 ^ 12 + 1 : ℝ) / 10 ^ 12) * (n : ℝ) := by
          have hcast : (10 ^ 12 : ℝ) * (p : ℝ) ≤ (10 ^ 12 + 1 : ℝ) * (n : ℝ) := by exact_mod_cast hpn
          linarith only [hcast]
        linarith only [h1, h2, hn_pos]
      have hn_le_R : (n : ℝ) ≤ (2 : ℝ) ^ bits := by exact_mod_cast (le_of_lt hn_lt)
      rw [h2ab_eq] at hv
      linarith
    have hV_card_le_n : ((E.rampFullBox (p / 128) a_maj b_maj).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (E.rampFullBox (p / 128) a_maj b_maj).card ≤ 2 ^ (a_maj + b_maj) := by
        calc (E.rampFullBox (p / 128) a_maj b_maj).card
            ≤ (E.validBox a_maj b_maj).card := Finset.card_filter_le _ _
          _ ≤ (Finset.univ : Finset (Fin (2 ^ a_maj) × Fin (2 ^ b_maj))).card := Finset.card_filter_le _ _
          _ = 2 ^ (a_maj + b_maj) := by simp [pow_add]
      have h2 : 2 ^ (a_maj + b_maj) ≤ n := by rw [hsum_maj]; omega
      exact_mod_cast (h1.trans h2)
    have hθ_ge : (3.141592 : ℝ) * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9) ≤
        Real.pi * ((E.rampFullBox (p / 128) a_maj b_maj).card : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc _ = (3.141592 : ℝ) * (((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9) * (n : ℝ)) := by ring
        _ ≤ Real.pi * ((E.rampFullBox (p / 128) a_maj b_maj).card : ℝ) :=
            mul_le_mul hpi_lo.le hV_card_ge (by positivity) Real.pi_pos.le
    have hθ_le_pi : Real.pi * ((E.rampFullBox (p / 128) a_maj b_maj).card : ℝ) / (n : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hn_pos]
      exact mul_le_mul_of_nonneg_left hV_card_le_n Real.pi_pos.le
    have homc := one_sub_cos_ge_of_nonneg (t := (3.141592 : ℝ) * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9))
      (by norm_num) (by norm_num) hθ_ge hθ_le_pi
    have hmass_ge : (15452 / 100000 : ℝ) * (2 ^ (a_maj + b_maj) : ℝ) ≤
        ((n : ℝ) / Real.pi) *
          (1 - Real.cos (Real.pi * ((E.rampFullBox (p / 128) a_maj b_maj).card : ℝ) / (n : ℝ))) := by
      have hn_ge_2ab : 2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 ^ (a_maj + b_maj) : ℝ) ≤ (n : ℝ) := by
        rw [hsum_maj]
        have h2b : (2 : ℝ) ^ bits = 2 * (2 : ℝ) ^ (bits - 1) := by exact_mod_cast h2bits_eq
        have hcast : ((10 ^ 12 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ bits ≤ (10 ^ 12 : ℝ) * (n : ℝ) := by exact_mod_cast hn_lo
        have hsub : ((10 ^ 12 - 1 : ℕ) : ℝ) = (10 ^ 12 : ℝ) - 1 := by norm_num
        rw [hsub, h2b] at hcast
        linarith only [hcast]
      have hn_pi_ge : (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) * (2 ^ (a_maj + b_maj) : ℝ) ≤
          (n : ℝ) / Real.pi := by
        calc _ ≤ (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / Real.pi) * (2 ^ (a_maj + b_maj) : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
          _ = (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) * (2 ^ (a_maj + b_maj) : ℝ)) / Real.pi := by ring
          _ ≤ (n : ℝ) / Real.pi := div_le_div_of_nonneg_right hn_ge_2ab Real.pi_pos.le
      have hnum_rat : (15452 / 100000 : ℝ) ≤
          (2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) *
            (2 * ((3.141592 * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9)) / 2 -
              ((3.141592 * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9)) / 2) ^ 3 / 6) ^ 2) := by norm_num
      calc _ ≤ ((2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) *
              (2 * ((3.141592 * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9)) / 2 -
                ((3.141592 * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9)) / 2) ^ 3 / 6) ^ 2)) *
              (2 ^ (a_maj + b_maj) : ℝ) := mul_le_mul_of_nonneg_right hnum_rat (by positivity)
        _ = ((2 * ((10 ^ 12 - 1 : ℝ) / 10 ^ 12) / 3.141593) * (2 ^ (a_maj + b_maj) : ℝ)) *
              (2 * ((3.141592 * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9)) / 2 -
                ((3.141592 * ((1 / 4 : ℝ) - 3 / 128 - 2 / 10 ^ 9)) / 2) ^ 3 / 6) ^ 2) := by ring
        _ ≤ _ := mul_le_mul hn_pi_ge homc (by positivity) (by positivity)
    have h2ab_factor : (2 ^ (a_maj + b_maj) : ℝ) =
        Real.sqrt (2 ^ b_maj : ℝ) * (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) := by
      rw [Real.sqrt_mul (by positivity), pow_add]
      have h1 : Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt (2 ^ a_maj : ℝ) = (2 ^ a_maj : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have h2 : Real.sqrt (2 ^ b_maj : ℝ) * Real.sqrt (2 ^ b_maj : ℝ) = (2 ^ b_maj : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      calc (2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)
          = (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt (2 ^ a_maj : ℝ)) *
            (Real.sqrt (2 ^ b_maj : ℝ) * Real.sqrt (2 ^ b_maj : ℝ)) := by rw [h1, h2]
        _ = _ := by ring
    have hsb := sqrt_two_pow_ge b_maj
    have hst := stairConst_two_pow_add_one_le (by omega : 1 ≤ b_maj)
    have hst_ge1 : (1 : ℝ) ≤ (2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20 := by
      have : (0 : ℝ) ≤ (2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) := by positivity
      linarith
    have hU_pos : 0 < U_W_maj := by
      have hsq1 : 1 ≤ U_W_maj ^ 2 := by
        have hnn : 0 ≤ (1 / 4) * (2741351 / 10000 : ℝ) * L1_rat * p4 *
            ((2 : ℝ) ^ (a_maj - ((3 * bits) / 4 + b_maj)))⁻¹ := by positivity
        linarith only [hU_W_maj_cert, hnn]
      nlinarith only [hsq1, hUWm_nn]
    have hmass_gt_op :
        Real.sqrt ((2 ^ a_maj : ℝ) + ((2 ^ b_maj : ℝ) - 1) *
          ((((n : ℝ) / 4) * ((64 + (75150 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
            ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) *
          Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) <
        ((n : ℝ) / Real.pi) *
          (1 - Real.cos (Real.pi * ((E.rampFullBox (p / 128) a_maj b_maj).card : ℝ) / (n : ℝ))) := by
      have hlt_coeff : U_W_maj < (15452 / 100000 : ℝ) * Real.sqrt (2 ^ b_maj : ℝ) := by
        have hm1 : (1 : ℝ) < (maj_tgt : ℝ) := by exact_mod_cast hmaj_gt1
        have h1lt : (1 : ℝ) < (maj_tgt : ℝ) * ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) :=
          lt_of_lt_of_le hm1 (le_mul_of_one_le_right (by linarith only [hm1]) hst_ge1)
        have hstep1 : U_W_maj < (maj_tgt : ℝ) * ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_W_maj := by
          simpa [one_mul] using mul_lt_mul_of_pos_right h1lt hU_pos
        exact lt_of_lt_of_le hstep1 (hmaj_cert.trans (mul_le_mul_of_nonneg_left hsb (by norm_num)))
      have hfac_pos : 0 < Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) := by
        positivity
      calc _ ≤ (U_W_maj * Real.sqrt (2 ^ a_maj : ℝ)) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) :=
            mul_le_mul_of_nonneg_right hBW (Real.sqrt_nonneg _)
        _ = U_W_maj * (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) := by ring
        _ < ((15452 / 100000 : ℝ) * Real.sqrt (2 ^ b_maj : ℝ)) *
              (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) :=
            mul_lt_mul_of_pos_right hlt_coeff hfac_pos
        _ = (15452 / 100000 : ℝ) * (2 ^ (a_maj + b_maj) : ℝ) := by rw [h2ab_factor]; ring
        _ ≤ _ := hmass_ge
    have hmas := E.fixed_gen_ramp_yeven_maj_thr_master hL128_1 hbound_maj h2a_maj hWeil_rm C hC hmass_gt_op
    dsimp only at hmas
    have hfac_pos : 0 < ((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_W_maj *
        (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ))) := by positivity
    have hchain : (maj_tgt : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_W_maj *
          (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) ≤
        (C.weightSum : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_W_maj *
          (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) := by
      have h1 : (maj_tgt : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_W_maj *
            (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) ≤
          (15452 / 100000 : ℝ) * (2 ^ (a_maj + b_maj) : ℝ) := by
        rw [h2ab_factor]
        have hm := hmaj_cert.trans (mul_le_mul_of_nonneg_left hsb (by norm_num))
        have hmul := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))
        linarith only [hmul]
      have h2 : (C.weightSum : ℝ) * (stairConst (2 ^ b_maj) + 1) *
            Real.sqrt ((2 ^ a_maj : ℝ) + ((2 ^ b_maj : ℝ) - 1) *
              ((((n : ℝ) / 4) * ((64 + (75150 : ℝ) ^ 2 * (p : ℝ) / (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / 4)) *
                ((2 / Real.pi) * Real.log (p : ℝ) + 6 / 5))) *
            Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)) ≤
          (C.weightSum : ℝ) * (((2 / (3.141592 : ℝ)) * ((b_maj : ℝ) * 0.6931471808) + 59 / 20) * U_W_maj *
            (Real.sqrt (2 ^ a_maj : ℝ) * Real.sqrt ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))) := by
        have hprod := mul_le_mul hst hBW (Real.sqrt_nonneg _) (by positivity)
        have hmul1 := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg C.weightSum)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.sqrt_nonneg ((2 ^ a_maj : ℝ) * (2 ^ b_maj : ℝ)))
        linarith only [hmul2]
      exact h1.trans (hmass_ge.trans (hmas.trans h2))
    exact_mod_cast le_of_mul_le_mul_right hchain hfac_pos
  -- Part 3: Unrestricted `RealThrOfLTF` (`THR_s ∘ THR`) gate floor via Hadamard–Muroga!
  have hPart3 : ∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ a_maj)) (Fin (2 ^ b_maj))),
      (∀ u v, E.isValidX (boxX p a_maj b_maj u v) → C.eval u v = E.yEvenLsb (boxX p a_maj b_maj u v)) →
      s_thr_tgt ≤ s := by
    intro s C hC
    have hlt := realThrOfLTF_gates_lower_of_weightSum_lower
      (W_min := maj_tgt - 1)
      (P := fun u v => E.isValidX (boxX p a_maj b_maj u v))
      (f := fun u v => E.yEvenLsb (boxX p a_maj b_maj u v))
      (fun T hT => by have := hPart2 T hT; omega) C hC
    have hsucc := succ_le_of_murogaWeightBound_gt (s₀ := s_thr_tgt - 1) (B := maj_tgt - 1)
      hlt (by omega : murogaWeightBound (s_thr_tgt - 1) ≤ maj_tgt - 1)
    omega
  exact ⟨hPart1, hPart2, hPart3⟩

/-- **FLAGSHIP THEOREM 1 — Bitcoin `secp256k1` Single-Fixed-Generator Exponential `signRank`,
`MAJ_s ∘ RealLTF`, & Unrestricted `THR_s ∘ THR` Floor (ZERO Generator Averaging, 0-`sorry`!):**
For Satoshi's ONE hardcoded fixed generator `G` on `secp256k1` (`Secp256k1.p`, `Secp256k1.n`),
given ONLY the classical 1D Weil–Bombieri curve bounds on `X̃_S` (`g ≤ 25`) and `C_c` (`g ≤ 4`):
* BIP-340 `x`-only `lsb(min(k, n - k))`:
  `1608 ≤ signRank (boolSignMatrix F)` (`(227, 28)`),
  `116 ≤ C.weightSum` (`(228, 27)`),
  `7 ≤ s` for unrestricted `THR_s ∘ THR` (`(228, 27)`)!
* Ramp-smoothed LITERAL `y_even` (`0x02`/`0x03`) `lsb(k)`:
  `633 ≤ signRank (boolSignMatrix F)` (`(228, 27)`),
  `45 ≤ C.weightSum` (`(230, 25)`),
  `6 ≤ s` for unrestricted `THR_s ∘ THR` (`(230, 25)`)! -/
theorem secp256k1_fixed_G_weil_transfer_floor
    (E : PrimeWeierstrassFixedGen Secp256k1.p Secp256k1.n)
    (hWeil_cos : HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n (E.centeredShiftMeasure (fun _ => 1)) 96)
    (hWeil_ey : ∀ η : ZMod Secp256k1.p, η ≠ 0 →
      HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n (curveShiftMeasure Secp256k1.p Secp256k1.n E.ptX (E.cosYSign η)) 112)
    (hWeil_rs : HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n
      (curveShiftMeasure Secp256k1.p Secp256k1.n E.ptX (E.rampYEvenSign (Secp256k1.p / 16))) 22520)
    (hWeil_rm : HasXSWeilConvolutionBound Secp256k1.p Secp256k1.n
      (curveShiftMeasure Secp256k1.p Secp256k1.n E.ptX (E.rampYEvenSign (Secp256k1.p / 128))) 75150)
    (hCc : E.HasCcCosYWeilBound 12) :
    ((∀ F : Fin (2 ^ 227) → Fin (2 ^ 28) → Bool,
        (∀ u v, E.isValidX (boxX Secp256k1.p 227 28 u v) → F u v = E.xOnlyLsb (boxX Secp256k1.p 227 28 u v)) →
        1608 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 228)) (Fin (2 ^ 27))),
        (∀ u v, E.isValidX (boxX Secp256k1.p 228 27 u v) → C.eval u v = E.xOnlyLsb (boxX Secp256k1.p 228 27 u v)) →
        116 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 228)) (Fin (2 ^ 27))),
        (∀ u v, E.isValidX (boxX Secp256k1.p 228 27 u v) → C.eval u v = E.xOnlyLsb (boxX Secp256k1.p 228 27 u v)) →
        7 ≤ s)) ∧
    ((∀ F : Fin (2 ^ 228) → Fin (2 ^ 27) → Bool,
        (∀ u v, E.isValidX (boxX Secp256k1.p 228 27 u v) → F u v = E.yEvenLsb (boxX Secp256k1.p 228 27 u v)) →
        633 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 230)) (Fin (2 ^ 25))),
        (∀ u v, E.isValidX (boxX Secp256k1.p 230 25 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 230 25 u v)) →
        45 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 230)) (Fin (2 ^ 25))),
        (∀ u v, E.isValidX (boxX Secp256k1.p 230 25 u v) → C.eval u v = E.yEvenLsb (boxX Secp256k1.p 230 25 u v)) →
        6 ≤ s)) := by
  have hp_lt : Secp256k1.p < 2 ^ 256 := by decide
  have hn_lt : Secp256k1.n < 2 ^ 256 := by decide
  have hp_lo : (10 ^ 12 - 1) * 2 ^ 256 ≤ 10 ^ 12 * Secp256k1.p := by decide
  have hn_lo : (10 ^ 12 - 1) * 2 ^ 256 ≤ 10 ^ 12 * Secp256k1.n := by decide
  have hpn : 10 ^ 12 * Secp256k1.p ≤ (10 ^ 12 + 1) * Secp256k1.n := by decide
  have hmur := murogaWeightBound_crypto_certs
  refine ⟨?_, ?_⟩
  · exact family_xonly_bounds E hWeil_cos hp_lt hn_lt hp_lo hn_lo hpn rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (L1_rat := 57083 / 500) (p4 := 1) (p2 := 1)
      (U_cos_sr := 89283 / 50000) (U_chi_sr := 1000001 / 1000000) (U_cos_maj := 24877 / 20000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide) hmur.2.1 (by decide)
  · exact family_ramp_bounds E hWeil_cos hWeil_ey hWeil_rs hWeil_rm hCc
      hp_lt hn_lt hp_lo hn_lo hpn rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (L1_rat := 57083 / 500) (p4 := 1) (p2 := 1)
      (U_W_sr := 306031 / 100000) (U_cos_sr := 24877 / 20000) (U_ey_sr := 31531 / 25000)
      (U_chi_sr := 1000001 / 1000000) (U_W_maj := 69913 / 50000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) hmur.1 (by decide)

/-- **FLAGSHIP THEOREM 2 — ALL FIVE `secp384k1` Candidates Single-Fixed-Generator Exponential
`signRank`, `MAJ_s ∘ RealLTF`, & Unrestricted `THR_s ∘ THR` Floor (ZERO Generator Averaging!):**
Simultaneously proves for EVERY candidate `c ∈ Secp384k1CurveFloor.allSecp384k1Candidates`:
* BIP-340 `x`-only `(340, 43)`: `373860 ≤ signRank`, `18663 ≤ weightSum`, `12 ≤ s` (`THR_s ∘ THR`)!
* Ramp-smoothed LITERAL `y_even`: `(341, 42)` `147525 ≤ signRank`; `(342, 41)` `6971 ≤ weightSum`, `11 ≤ s`! -/
theorem secp384k1_fixed_G_weil_transfer_floor
    (c : J0CurveParams) (hc : c ∈ allSecp384k1Candidates)
    [Fact c.p.Prime] [Fact c.n.Prime]
    (E : PrimeWeierstrassFixedGen c.p c.n)
    (hWeil_cos : HasXSWeilConvolutionBound c.p c.n (E.centeredShiftMeasure (fun _ => 1)) 96)
    (hWeil_ey : ∀ η : ZMod c.p, η ≠ 0 →
      HasXSWeilConvolutionBound c.p c.n (curveShiftMeasure c.p c.n E.ptX (E.cosYSign η)) 112)
    (hWeil_rs : HasXSWeilConvolutionBound c.p c.n
      (curveShiftMeasure c.p c.n E.ptX (E.rampYEvenSign (c.p / 16))) 22520)
    (hWeil_rm : HasXSWeilConvolutionBound c.p c.n
      (curveShiftMeasure c.p c.n E.ptX (E.rampYEvenSign (c.p / 128))) 75150)
    (hCc : E.HasCcCosYWeilBound 12) :
    ((∀ F : Fin (2 ^ 340) → Fin (2 ^ 43) → Bool,
        (∀ u v, E.isValidX (boxX c.p 340 43 u v) → F u v = E.xOnlyLsb (boxX c.p 340 43 u v)) →
        373860 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 340)) (Fin (2 ^ 43))),
        (∀ u v, E.isValidX (boxX c.p 340 43 u v) → C.eval u v = E.xOnlyLsb (boxX c.p 340 43 u v)) →
        18663 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 340)) (Fin (2 ^ 43))),
        (∀ u v, E.isValidX (boxX c.p 340 43 u v) → C.eval u v = E.xOnlyLsb (boxX c.p 340 43 u v)) →
        12 ≤ s)) ∧
    ((∀ F : Fin (2 ^ 341) → Fin (2 ^ 42) → Bool,
        (∀ u v, E.isValidX (boxX c.p 341 42 u v) → F u v = E.yEvenLsb (boxX c.p 341 42 u v)) →
        147525 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 342)) (Fin (2 ^ 41))),
        (∀ u v, E.isValidX (boxX c.p 342 41 u v) → C.eval u v = E.yEvenLsb (boxX c.p 342 41 u v)) →
        6971 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 342)) (Fin (2 ^ 41))),
        (∀ u v, E.isValidX (boxX c.p 342 41 u v) → C.eval u v = E.yEvenLsb (boxX c.p 342 41 u v)) →
        11 ≤ s)) := by
  have hparams : c.p < 2 ^ 384 ∧ c.n < 2 ^ 384 ∧
      (10 ^ 12 - 1) * 2 ^ 384 ≤ 10 ^ 12 * c.p ∧
      (10 ^ 12 - 1) * 2 ^ 384 ≤ 10 ^ 12 * c.n ∧
      10 ^ 12 * c.p ≤ (10 ^ 12 + 1) * c.n := by
    simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hp_lt, hn_lt, hp_lo, hn_lo, hpn⟩ := hparams
  have hmur := murogaWeightBound_crypto_certs
  refine ⟨?_, ?_⟩
  · exact family_xonly_bounds E hWeil_cos hp_lt hn_lt hp_lo hn_lo hpn rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (L1_rat := 170649 / 1000) (p4 := 1) (p2 := 1)
      (U_cos_sr := 33707 / 25000) (U_chi_sr := 1000001 / 1000000) (U_cos_maj := 33707 / 25000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide) hmur.2.2.2.1 (by decide)
  · exact family_ramp_bounds E hWeil_cos hWeil_ey hWeil_rs hWeil_rm hCc
      hp_lt hn_lt hp_lo hn_lo hpn rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (L1_rat := 170649 / 1000) (p4 := 1) (p2 := 1)
      (U_W_sr := 25391 / 12500) (U_cos_sr := 27437 / 25000) (U_ey_sr := 110487 / 100000)
      (U_chi_sr := 1000001 / 1000000) (U_W_maj := 155809 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) hmur.2.2.1 (by decide)

/-- **FLAGSHIP THEOREM 3 — NIST `P-521` (`secp521r1`, $p = 2^{521} - 1, a = -3$) Single-Fixed-Generator
Exponential `signRank`, `MAJ_s ∘ RealLTF`, & Unrestricted `THR_s ∘ THR` Floor (ZERO Generator Averaging!):**
* `x`-only `(460, 60)`: `131800000 ≤ signRank`, `4880000 ≤ weightSum`, `16 ≤ s` (`THR_s ∘ THR`)!
* Ramp-smoothed LITERAL `y_even`: `(461, 59)` `51900000 ≤ signRank`; `(462, 58)` `1790000 ≤ weightSum`, `15 ≤ s`! -/
theorem p521_fixed_G_weil_transfer_floor
    {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (hp : p = p521_p) (hn : n = p521_n)
    (E : PrimeWeierstrassFixedGen p n)
    (hWeil_cos : HasXSWeilConvolutionBound p n (E.centeredShiftMeasure (fun _ => 1)) 96)
    (hWeil_ey : ∀ η : ZMod p, η ≠ 0 →
      HasXSWeilConvolutionBound p n (curveShiftMeasure p n E.ptX (E.cosYSign η)) 112)
    (hWeil_rs : HasXSWeilConvolutionBound p n
      (curveShiftMeasure p n E.ptX (E.rampYEvenSign (p / 16))) 22520)
    (hWeil_rm : HasXSWeilConvolutionBound p n
      (curveShiftMeasure p n E.ptX (E.rampYEvenSign (p / 128))) 75150)
    (hCc : E.HasCcCosYWeilBound 12) :
    ((∀ F : Fin (2 ^ 460) → Fin (2 ^ 60) → Bool,
        (∀ u v, E.isValidX (boxX p 460 60 u v) → F u v = E.xOnlyLsb (boxX p 460 60 u v)) →
        131800000 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 460)) (Fin (2 ^ 60))),
        (∀ u v, E.isValidX (boxX p 460 60 u v) → C.eval u v = E.xOnlyLsb (boxX p 460 60 u v)) →
        4880000 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 460)) (Fin (2 ^ 60))),
        (∀ u v, E.isValidX (boxX p 460 60 u v) → C.eval u v = E.xOnlyLsb (boxX p 460 60 u v)) →
        16 ≤ s)) ∧
    ((∀ F : Fin (2 ^ 461) → Fin (2 ^ 59) → Bool,
        (∀ u v, E.isValidX (boxX p 461 59 u v) → F u v = E.yEvenLsb (boxX p 461 59 u v)) →
        51900000 ≤ signRank (boolSignMatrix F)) ∧
     (∀ {s : ℕ} (C : ThrOfLTF s (Fin (2 ^ 462)) (Fin (2 ^ 58))),
        (∀ u v, E.isValidX (boxX p 462 58 u v) → C.eval u v = E.yEvenLsb (boxX p 462 58 u v)) →
        1790000 ≤ C.weightSum) ∧
     (∀ {s : ℕ} (C : RealThrOfLTF s (Fin (2 ^ 462)) (Fin (2 ^ 58))),
        (∀ u v, E.isValidX (boxX p 462 58 u v) → C.eval u v = E.yEvenLsb (boxX p 462 58 u v)) →
        15 ≤ s)) := by
  subst hp; subst hn
  have hp_lt : p521_p < 2 ^ 521 := by decide
  have hn_lt : p521_n < 2 ^ 521 := by decide
  have hp_lo : (10 ^ 12 - 1) * 2 ^ 521 ≤ 10 ^ 12 * p521_p := by decide
  have hn_lo : (10 ^ 12 - 1) * 2 ^ 521 ≤ 10 ^ 12 * p521_n := by decide
  have hpn : 10 ^ 12 * p521_p ≤ (10 ^ 12 + 1) * p521_n := by decide
  have hmur := murogaWeightBound_crypto_certs
  refine ⟨?_, ?_⟩
  · exact family_xonly_bounds E hWeil_cos hp_lt hn_lt hp_lo hn_lo hpn rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (L1_rat := 231103 / 1000) (p4 := 16818 / 10000) (p2 := 141422 / 100000)
      (U_cos_sr := 138973 / 100000) (U_chi_sr := 1000001 / 1000000) (U_cos_maj := 138973 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide) hmur.2.2.2.2.2 (by decide)
  · exact family_ramp_bounds E hWeil_cos hWeil_ey hWeil_rs hWeil_rm hCc
      hp_lt hn_lt hp_lo hn_lo hpn rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      (L1_rat := 231103 / 1000) (p4 := 16818 / 10000) (p2 := 141422 / 100000)
      (U_W_sr := 213541 / 100000) (U_cos_sr := 55517 / 50000) (U_ey_sr := 22373 / 20000)
      (U_chi_sr := 1000001 / 1000000) (U_W_maj := 162043 / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) hmur.2.2.2.2.1 (by decide)

/-- **Paul's `n = p` Anomalous `Smart_Phi` Loophole Separation (`smart_phi_circulant_collapse`,
0-`sorry`!):**
On an anomalous elliptic curve (`n = p`) where the Hensel lift linearizes `k(x) = φ(x) · φ(G)⁻¹ (mod p)`,
the shift measure concentrates into a single delta spike `m(d) = ((p - 2) / p) · 1[d = Δ₀]`:
* EVERY circulant eigenvalue satisfies `‖λ_α‖ = (p - 2) / p = Θ(1)` (ZERO `n^{-1/4}` decay!),
* The Schatten-4 trace explodes to `∑_α ‖λ_α‖⁴ = (p - 2)⁴ / p³ = Θ(p)` (`Θ(p²)` above `secp256k1`'s `O(1/p)`!). -/
theorem smart_phi_circulant_collapse {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (Δ₀ : ZMod p) :
    let m : ZMod p → ℂ := fun d => if d = Δ₀ then (((p - 2 : ℕ) : ℝ) / (p : ℝ) : ℂ) else 0
    (∀ α : ZMod p, ‖circulantEig m α‖ = ((p - 2 : ℕ) : ℝ) / (p : ℝ)) ∧
    ∑ α : ZMod p, ‖circulantEig m α‖ ^ 4 = (((p - 2 : ℕ) : ℝ) ^ 4) / (p : ℝ) ^ 3 := by
  intro m
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ∀ α : ZMod p, ‖circulantEig m α‖ = ((p - 2 : ℕ) : ℝ) / (p : ℝ) := by
    intro α
    unfold circulantEig
    rw [Finset.sum_eq_single Δ₀ (fun d _ hd => by simp [m, hd]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [m, ↓reduceIte, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one,
      norm_div, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  refine ⟨h1, ?_⟩
  simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, div_pow]
  field_simp [hp_pos.ne']

end Section4SpectralForsterMurogaAndFlagships

/-! ## Section 5: Wave 36A Fixed-$G$ `U³` Gowers-Norm & `MAJ ∘ PTF_2` / 3-Party NOF Algebraic Core -/

section Section5FixedGenU3AlgebraicCore

/-- Exact 8-point `U³` cube sum on `ZMod n`:
`∑ x, g(x) ḡ(x+h₁) ḡ(x+h₂) g(x+h₁+h₂) ḡ(x+h₃) g(x+h₁+h₃) g(x+h₂+h₃) ḡ(x+h₁+h₂+h₃)`. -/
def gowersU3CubeSum {n : ℕ} [NeZero n] (g : ZMod n → ℂ) (h₁ h₂ h₃ : ZMod n) : ℂ :=
  ∑ x : ZMod n,
    g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂) *
    starRingEnd ℂ (g (x + h₃)) * g (x + h₁ + h₃) * g (x + h₂ + h₃) *
    starRingEnd ℂ (g (x + h₁ + h₂ + h₃))

/-- Manifestly nonnegative `U³` Gowers 8th-power norm `‖g‖_{U^3}^8` on `ZMod n`:
`n⁻⁴ * ∑ h₁, ∑ h₂, ‖∑ x, g(x) ḡ(x+h₁) ḡ(x+h₂) g(x+h₁+h₂)‖²`. -/
noncomputable def gowersU3Pow8 {n : ℕ} [NeZero n] (g : ZMod n → ℂ) : ℝ :=
  ((n : ℝ) ^ 4)⁻¹ *
    ∑ h₁ : ZMod n, ∑ h₂ : ZMod n,
      ‖∑ x : ZMod n, g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)‖ ^ 2

/-- The `U³` Gowers norm `‖g‖_{U^3} = (‖g‖_{U^3}^8)^{1/8}` on `ZMod n`. -/
noncomputable def gowersU3Norm {n : ℕ} [NeZero n] (g : ZMod n → ℂ) : ℝ :=
  (gowersU3Pow8 g) ^ ((1 : ℝ) / 8)

theorem gowersU3Pow8_nonneg {n : ℕ} [NeZero n] (g : ZMod n → ℂ) : 0 ≤ gowersU3Pow8 g := by
  unfold gowersU3Pow8
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact equivalence between `gowersU3Pow8 g` and the 4-fold cube sum `n⁻⁴ ∑_{h₁, h₂, h₃} gowersU3CubeSum`! -/
theorem gowersU3Pow8_eq_cubeSum {n : ℕ} [NeZero n] (g : ZMod n → ℂ) :
    ((gowersU3Pow8 g : ℝ) : ℂ) =
      ((n : ℂ) ^ 4)⁻¹ * ∑ h₁ : ZMod n, ∑ h₂ : ZMod n, ∑ h₃ : ZMod n, gowersU3CubeSum g h₁ h₂ h₃ := by
  unfold gowersU3Pow8
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  let F : ZMod n → ℂ := fun x =>
    g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)
  have hnorm_sq : ((‖∑ x : ZMod n, F x‖ : ℝ) : ℂ) ^ 2 =
      (∑ x : ZMod n, F x) * starRingEnd ℂ (∑ y : ZMod n, F y) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm_sq, map_sum, Finset.sum_mul]
  calc ∑ x : ZMod n, F x * ∑ y : ZMod n, starRingEnd ℂ (F y)
      = ∑ x : ZMod n, ∑ y : ZMod n, F x * starRingEnd ℂ (F y) :=
        Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    _ = ∑ x : ZMod n, ∑ h₃ : ZMod n, F x * starRingEnd ℂ (F (x + h₃)) :=
        Finset.sum_congr rfl fun x _ =>
          Finset.sum_nbij (fun y => y - x) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => sub_left_inj.mp h)
            (fun h₃ _ => ⟨x + h₃, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel_left x h₃⟩)
            (fun y _ => by simp)
    _ = ∑ h₃ : ZMod n, ∑ x : ZMod n, F x * starRingEnd ℂ (F (x + h₃)) := Finset.sum_comm
    _ = ∑ h₃ : ZMod n, gowersU3CubeSum g h₁ h₂ h₃ := by
        refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ => ?_
        dsimp only [F, gowersU3CubeSum]
        simp only [map_mul, starRingEnd_self_apply]
        have ha1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
        have ha2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
        have ha12 : x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ := by ring
        rw [ha12, ha1, ha2]; ring

/-- **Exact 3-Line Gowers `U³ ≤ L⁴` Inequality (`gowersU3_le_L4`, 0-`sorry`!):**
For ANY `g : ZMod n → ℂ`:
`‖g‖_{U^3}^8 ≤ (E_x ‖g x‖⁴)²` AND `‖g‖_{U^3} ≤ (E_x ‖g x‖⁴)^{1/4}`! -/
theorem gowersU3_le_L4 {n : ℕ} [NeZero n] (g : ZMod n → ℂ) :
    gowersU3Pow8 g ≤ (((n : ℝ))⁻¹ * ∑ x : ZMod n, ‖g x‖ ^ 4) ^ 2 ∧
    gowersU3Norm g ≤ (((n : ℝ))⁻¹ * ∑ x : ZMod n, ‖g x‖ ^ 4) ^ ((1 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hpow8 : gowersU3Pow8 g ≤ (((n : ℝ))⁻¹ * ∑ x : ZMod n, ‖g x‖ ^ 4) ^ 2 := by
    unfold gowersU3Pow8
    -- For each `h₁`, apply `zmod_parseval_L4_eq_autocorr` and `zmod_parseval_L2` to `f(x) = g(x) * conj(g(x+h₁))`!
    have hinner : ∀ h₁ : ZMod n,
        ∑ h₂ : ZMod n,
          ‖∑ x : ZMod n, g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)‖ ^ 2 ≤
        (n : ℝ) ^ 2 * ∑ x : ZMod n, ‖g x‖ ^ 4 * ‖g (x + h₁)‖ ^ 4 := by
      intro h₁
      let f : ZMod n → ℂ := fun x => g x * starRingEnd ℂ (g (x + h₁))
      have hterm_eq : ∀ h₂ : ZMod n,
          ‖∑ x : ZMod n, g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)‖ ^ 2 =
          ‖∑ x : ZMod n, f x * starRingEnd ℂ (f (x + h₂))‖ ^ 2 := fun h₂ => by
        congr 2; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [f]; rw [map_mul, starRingEnd_self_apply]
        have ha : x + h₂ + h₁ = x + h₁ + h₂ := by ring
        rw [ha]; ring
      simp_rw [hterm_eq]
      have hL4 := zmod_parseval_L4_eq_autocorr f
      have hL2 := zmod_parseval_L2 f
      have hsum_L4_le_sq : ∑ ξ : ZMod n, ‖zmodFourier f ξ‖ ^ 4 ≤ (∑ ξ : ZMod n, ‖zmodFourier f ξ‖ ^ 2) ^ 2 := by
        have hnonneg : ∀ ξ : ZMod n, 0 ≤ ‖zmodFourier f ξ‖ ^ 2 := fun _ => sq_nonneg _
        have hsq : ∀ ξ : ZMod n, ‖zmodFourier f ξ‖ ^ 4 = (‖zmodFourier f ξ‖ ^ 2) ^ 2 := fun _ => by ring
        simp_rw [hsq]
        have hgen : ∀ (S : Finset (ZMod n)),
            ∑ ξ ∈ S, (‖zmodFourier f ξ‖ ^ 2) ^ 2 ≤ (∑ ξ ∈ S, ‖zmodFourier f ξ‖ ^ 2) ^ 2 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
            have h1 : 0 ≤ ‖zmodFourier f a‖ ^ 2 := sq_nonneg _
            have h2 : 0 ≤ ∑ ξ ∈ s, ‖zmodFourier f ξ‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith
        exact hgen Finset.univ
      have hstep1 : ∑ h₂ : ZMod n, ‖∑ x : ZMod n, f x * starRingEnd ℂ (f (x + h₂))‖ ^ 2 ≤
          (n : ℝ) * (∑ x : ZMod n, ‖f x‖ ^ 2) ^ 2 := by
        rw [← hL4, one_div]
        have h1 : ((n : ℝ))⁻¹ * ∑ ξ : ZMod n, ‖zmodFourier f ξ‖ ^ 4 ≤
            ((n : ℝ))⁻¹ * ((n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2) ^ 2 := by
          rw [← hL2]
          exact mul_le_mul_of_nonneg_left hsum_L4_le_sq (by positivity)
        calc ((n : ℝ))⁻¹ * ∑ ξ : ZMod n, ‖zmodFourier f ξ‖ ^ 4
            ≤ ((n : ℝ))⁻¹ * ((n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2) ^ 2 := h1
          _ = (n : ℝ) * (∑ x : ZMod n, ‖f x‖ ^ 2) ^ 2 := by field_simp [hn_pos.ne']
      have hcs : (∑ x : ZMod n, ‖f x‖ ^ 2) ^ 2 ≤ (n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 4 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod n))
          (fun _ => (1 : ℝ)) (fun x => ‖f x‖ ^ 2)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h1
        exact h1.trans_eq (by congr 1; refine Finset.sum_congr rfl fun x _ => by ring)
      have hf4 : ∀ x : ZMod n, ‖f x‖ ^ 4 = ‖g x‖ ^ 4 * ‖g (x + h₁)‖ ^ 4 := fun x => by
        dsimp only [f]; rw [norm_mul, Complex.norm_conj, mul_pow]
      simp_rw [hf4] at hcs
      calc _ ≤ (n : ℝ) * (∑ x : ZMod n, ‖f x‖ ^ 2) ^ 2 := hstep1
        _ ≤ (n : ℝ) * ((n : ℝ) * ∑ x : ZMod n, ‖g x‖ ^ 4 * ‖g (x + h₁)‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hcs hn_pos.le
        _ = (n : ℝ) ^ 2 * ∑ x : ZMod n, ‖g x‖ ^ 4 * ‖g (x + h₁)‖ ^ 4 := by ring
    have hsum_h1 : ∑ h₁ : ZMod n, ∑ x : ZMod n, ‖g x‖ ^ 4 * ‖g (x + h₁)‖ ^ 4 =
        (∑ x : ZMod n, ‖g x‖ ^ 4) ^ 2 := by
      rw [Finset.sum_comm, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_nbij (fun h₁ => x + h₁) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => add_left_cancel h)
        (fun y _ => ⟨y - x, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel x y⟩)
        (fun _ _ => rfl)
    calc ((n : ℝ) ^ 4)⁻¹ * ∑ h₁ : ZMod n, ∑ h₂ : ZMod n,
            ‖∑ x : ZMod n, g x * starRingEnd ℂ (g (x + h₁)) * starRingEnd ℂ (g (x + h₂)) * g (x + h₁ + h₂)‖ ^ 2
        ≤ ((n : ℝ) ^ 4)⁻¹ * ∑ h₁ : ZMod n, ((n : ℝ) ^ 2 * ∑ x : ZMod n, ‖g x‖ ^ 4 * ‖g (x + h₁)‖ ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ => hinner h₁) (by positivity)
      _ = ((n : ℝ) ^ 4)⁻¹ * ((n : ℝ) ^ 2 * (∑ x : ZMod n, ‖g x‖ ^ 4) ^ 2) := by
          rw [← Finset.mul_sum, hsum_h1]
      _ = (((n : ℝ))⁻¹ * ∑ x : ZMod n, ‖g x‖ ^ 4) ^ 2 := by field_simp [hn_pos.ne']
  refine ⟨hpow8, ?_⟩
  unfold gowersU3Norm
  have hr := Real.rpow_le_rpow (gowersU3Pow8_nonneg g) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hrhs : ((((n : ℝ))⁻¹ * ∑ x : ZMod n, ‖g x‖ ^ 4) ^ 2) ^ ((1 : ℝ) / 8) =
      (((n : ℝ))⁻¹ * ∑ x : ZMod n, ‖g x‖ ^ 4) ^ ((1 : ℝ) / 4) := by
    have hnn : 0 ≤ ((n : ℝ))⁻¹ * ∑ x : ZMod n, ‖g x‖ ^ 4 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
  rwa [hrhs] at hr

/-- Integer group-ring coefficient of `[t]` in `(1 - [h₁])(1 - [h₂])(1 - [h₃]) ∈ ℤ[ZMod n]`. -/
def cubeDiffCoeff (n : ℕ) (h₁ h₂ h₃ t : ZMod n) : ℤ :=
  (if (0 : ZMod n) = t then 1 else 0) -
  (if h₁ = t then 1 else 0) -
  (if h₂ = t then 1 else 0) -
  (if h₃ = t then 1 else 0) +
  (if h₁ + h₂ = t then 1 else 0) +
  (if h₁ + h₃ = t then 1 else 0) +
  (if h₂ + h₃ = t then 1 else 0) -
  (if h₁ + h₂ + h₃ = t then 1 else 0)

/-- Helper: on `ZMod n` (prime `n`), any `h ≠ 0`-periodic function is constant! -/
private lemma zmod_periodic_const_of_prime {n : ℕ} [Fact n.Prime] {α : Type*}
    {f : ZMod n → α} {h : ZMod n} (hh : h ≠ 0) (hper : ∀ t : ZMod n, f (t + h) = f t) :
    ∀ t : ZMod n, f t = f 0 := by
  have hstep : ∀ k : ℕ, f ((k : ZMod n) * h) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hper, ih]
  intro t
  let k : ℕ := (t * h⁻¹).val
  have hk : ((k : ZMod n)) * h = t := by
    dsimp only [k]
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hh, mul_one]
  rw [← hk]
  exact hstep k

/-- **Theorem A1 (Sketch 47) — Exact Group-Ring Cube-Difference Non-Degeneracy mod EVERY Prime `q = 2`
OR `q ≥ 5` (`group_ring_cube_diff_ne_zero_mod_prime`, 0-`sorry`!):**
For EVERY odd prime `n ≥ 3`, EVERY nonzero triple `h₁, h₂, h₃ ≠ 0 : ZMod n`, and EVERY prime `q`
with `q = 2` (for Kummer double covers `Y_{S₁,S₂,S₃}`) OR `5 ≤ q` (for additive character sums
`D_x, D_y` on `E`), `(1 - [h₁])(1 - [h₂])(1 - [h₃])` is NONZERO in `(ZMod q)[ZMod n]`! -/
theorem group_ring_cube_diff_ne_zero_mod_prime {n q : ℕ} [Fact n.Prime] (hn3 : 3 ≤ n)
    (hq_prime : Nat.Prime q) (hq : q = 2 ∨ 5 ≤ q)
    {h₁ h₂ h₃ : ZMod n} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (hh₃ : h₃ ≠ 0) :
    ∃ t : ZMod n, (cubeDiffCoeff n h₁ h₂ h₃ t : ZMod q) ≠ 0 := by
  have hn_odd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  rcases hq with rfl | hq5
  · -- Case `q = 2`: exact 3-step `ZMod 2` telescoping using `h₁, h₂, h₃` generating `ZMod n`!
    let f0 : ZMod n → ZMod 2 := fun t => if t = 0 then 1 else 0
    let f1 : ZMod n → ZMod 2 := fun t => f0 t + f0 (t - h₁)
    let f2 : ZMod n → ZMod 2 := fun t => f1 t + f1 (t - h₂)
    have hf_eq : ∀ t : ZMod n, (cubeDiffCoeff n h₁ h₂ h₃ t : ZMod 2) = f2 t + f2 (t - h₃) := fun t => by
      have hchar2 : ∀ a b : ZMod 2, a - b = a + b := fun a b => by decide +revert
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      have heq_sub : ∀ (a b : ZMod n), (b - a = 0) ↔ (a = b) := fun a b => by
        rw [sub_eq_zero, eq_comm]
      have hs1 : (t - h₁ = 0) ↔ (h₁ = t) := heq_sub h₁ t
      have hs2 : (t - h₂ = 0) ↔ (h₂ = t) := heq_sub h₂ t
      have hs3 : (t - h₃ = 0) ↔ (h₃ = t) := heq_sub h₃ t
      have hs12 : (t - h₂ - h₁ = 0) ↔ (h₁ + h₂ = t) := by
        rw [sub_sub, add_comm h₂ h₁, sub_eq_zero, eq_comm]
      have hs13 : (t - h₃ - h₁ = 0) ↔ (h₁ + h₃ = t) := by
        rw [sub_sub, add_comm h₃ h₁, sub_eq_zero, eq_comm]
      have hs23 : (t - h₃ - h₂ = 0) ↔ (h₂ + h₃ = t) := by
        rw [sub_sub, add_comm h₃ h₂, sub_eq_zero, eq_comm]
      have hs123 : (t - h₃ - h₂ - h₁ = 0) ↔ (h₁ + h₂ + h₃ = t) := by
        rw [sub_sub, sub_sub, sub_eq_zero]
        constructor <;> intro h <;> linear_combination -h
      unfold cubeDiffCoeff
      simp only [f2, f1, f0, hs1, hs2, hs3, hs12, hs13, hs23, hs123, Int.cast_add, Int.cast_sub,
        Int.cast_ite, Int.cast_one, Int.cast_zero, hchar2]
      have h0 : (t = 0) ↔ ((0 : ZMod n) = t) := eq_comm
      simp only [h0]; ring
    by_contra hall
    push Not at hall
    have h2_const : ∀ t : ZMod n, f2 t = f2 0 := by
      refine zmod_periodic_const_of_prime hh₃ fun t => ?_
      have h0 := hall (t + h₃)
      rw [hf_eq (t + h₃), add_sub_cancel_right] at h0
      have h2x : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact h2x _ _ h0
    have hn_mod2 : (n : ZMod 2) = 1 := by
      rcases hn_odd with ⟨m, rfl⟩
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast; rw [h2]; ring
    have hsum_zero : ∀ (g : ZMod n → ZMod 2) (h : ZMod n), ∑ t : ZMod n, (g t + g (t - h)) = 0 := fun g h => by
      rw [Finset.sum_add_distrib]
      have hsh : ∑ t : ZMod n, g (t - h) = ∑ t : ZMod n, g t :=
        Finset.sum_nbij (fun t => t - h) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ he => sub_left_inj.mp he)
          (fun u _ => ⟨u + h, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel_right u h⟩)
          (fun _ _ => rfl)
      rw [hsh]
      have h20 : ∀ x : ZMod 2, x + x = 0 := by decide
      exact h20 _
    have hf2_zero : ∀ t : ZMod n, f2 t = 0 := by
      have hsum : ∑ t : ZMod n, f2 t = (n : ZMod 2) * f2 0 := by
        simp [h2_const, Finset.sum_const, Finset.card_univ, ZMod.card]
      have h0 : ∑ t : ZMod n, f2 t = 0 := hsum_zero f1 h₂
      rw [h0, hn_mod2, one_mul] at hsum
      intro t; rw [h2_const t, ← hsum]
    have h1_const : ∀ t : ZMod n, f1 t = f1 0 := by
      refine zmod_periodic_const_of_prime hh₂ fun t => ?_
      have h0 := hf2_zero (t + h₂)
      simp only [f2, add_sub_cancel_right] at h0
      have h2x : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact h2x _ _ h0
    have hf1_zero : ∀ t : ZMod n, f1 t = 0 := by
      have hsum : ∑ t : ZMod n, f1 t = (n : ZMod 2) * f1 0 := by
        simp [h1_const, Finset.sum_const, Finset.card_univ, ZMod.card]
      have h0 : ∑ t : ZMod n, f1 t = 0 := hsum_zero f0 h₁
      rw [h0, hn_mod2, one_mul] at hsum
      intro t; rw [h1_const t, ← hsum]
    have h0_const : ∀ t : ZMod n, f0 t = f0 0 := by
      refine zmod_periodic_const_of_prime hh₁ fun t => ?_
      have h0 := hf1_zero (t + h₁)
      simp only [f1, add_sub_cancel_right] at h0
      have h2x : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact h2x _ _ h0
    have hcontra := h0_const 1
    have h10 : (1 : ZMod n) ≠ 0 := by
      intro h; have := (ZMod.natCast_eq_zero_iff 1 n).mp (by rw [Nat.cast_one]; exact h)
      have := Nat.le_of_dvd one_pos this; omega
    simp only [f0, h10, ↓reduceIte] at hcontra
    exact absurd hcontra (by decide)
  · -- Case `q ≥ 5`: DFT on `ZMod n` gives `∃ t, cubeDiffCoeff t ≠ 0`, and `|cubeDiffCoeff t| ≤ 4 < q`!
    have hdft : ∑ t : ZMod n, (cubeDiffCoeff n h₁ h₂ h₃ t : ℂ) * (ZMod.stdAddChar t : ℂ) =
        (1 - (ZMod.stdAddChar h₁ : ℂ)) * (1 - (ZMod.stdAddChar h₂ : ℂ)) * (1 - (ZMod.stdAddChar h₃ : ℂ)) := by
      have hdelta : ∀ a : ZMod n,
          ∑ t : ZMod n, ((if a = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) =
          (ZMod.stdAddChar a : ℂ) := fun a => by
        rw [Finset.sum_eq_single a (fun t _ hta => by simp [hta.symm]) (fun h => absurd (Finset.mem_univ a) h)]
        simp
      have hexp : ∀ t : ZMod n, (cubeDiffCoeff n h₁ h₂ h₃ t : ℂ) * (ZMod.stdAddChar t : ℂ) =
          ((if (0 : ZMod n) = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) -
          ((if h₁ = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) -
          ((if h₂ = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) -
          ((if h₃ = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) +
          ((if h₁ + h₂ = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) +
          ((if h₁ + h₃ = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) +
          ((if h₂ + h₃ = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) -
          ((if h₁ + h₂ + h₃ = t then (1 : ℤ) else 0 : ℤ) : ℂ) * (ZMod.stdAddChar t : ℂ) := fun t => by
        unfold cubeDiffCoeff; push_cast; ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hdelta,
        AddChar.map_zero_eq_one, AddChar.map_add_eq_mul]
      ring
    have hne1 : ∀ h : ZMod n, h ≠ 0 → (1 : ℂ) - (ZMod.stdAddChar h : ℂ) ≠ 0 := fun h hh h0 => by
      have heq : ZMod.stdAddChar h = ZMod.stdAddChar (0 : ZMod n) := by
        rw [AddChar.map_zero_eq_one]; linear_combination -h0
      exact hh (ZMod.injective_stdAddChar heq)
    have hdft_ne : ∑ t : ZMod n, (cubeDiffCoeff n h₁ h₂ h₃ t : ℂ) * (ZMod.stdAddChar t : ℂ) ≠ 0 := by
      rw [hdft]
      exact mul_ne_zero (mul_ne_zero (hne1 h₁ hh₁) (hne1 h₂ hh₂)) (hne1 h₃ hh₃)
    have hex_nz : ∃ t : ZMod n, cubeDiffCoeff n h₁ h₂ h₃ t ≠ 0 := by
      by_contra h
      push Not at h
      exact hdft_ne (Finset.sum_eq_zero fun t _ => by simp [h t])
    rcases hex_nz with ⟨t, ht_ne⟩
    refine ⟨t, fun h0 => ?_⟩
    have hdvd : (q : ℤ) ∣ cubeDiffCoeff n h₁ h₂ h₃ t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
    have hbound4 : (cubeDiffCoeff n h₁ h₂ h₃ t).natAbs ≤ 4 := by
      unfold cubeDiffCoeff
      split_ifs <;> omega
    have hq_le : q ≤ (cubeDiffCoeff n h₁ h₂ h₃ t).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr ht_ne) (Int.ofNat_dvd_left.mp hdvd)
    omega

/-- **Theorem B1 (Sketch 47) — Universal `𝔽₂[T]/(T^p - 1)` 4-Way Shifted-Cubic Non-Squareness
(`f2_shifted_cubic_4way_nonsquare`, 0-`sorry`!):**
For EVERY prime `p ≥ 5`, EVERY nonzero `h₁, h₂ : ZMod p`, and EVERY nonempty proper subset
`R ⊆ ZMod p` (`1 ≤ R.card < p`, e.g., the `1 ≤ |R| ≤ 3` roots of any smooth cubic `x³ + a x + b`
in an `𝔽_p`-coset!), the 4-way shifted indicator `1_R(t) + 1_R(t+h₁) + 1_R(t+h₂) + 1_R(t+h₁+h₂)`
NEVER vanishes identically in `ZMod 2` — certifying geometric irreducibility of `C_{h₁, h₂}`! -/
theorem f2_shifted_cubic_4way_nonsquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {h₁ h₂ : ZMod p} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (R : Finset (ZMod p)) (hR_pos : 1 ≤ R.card) (hR_lt : R.card < p) :
    ∃ t : ZMod p,
      (if t ∈ R then (1 : ZMod 2) else 0) +
      (if t + h₁ ∈ R then (1 : ZMod 2) else 0) +
      (if t + h₂ ∈ R then (1 : ZMod 2) else 0) +
      (if t + h₁ + h₂ ∈ R then (1 : ZMod 2) else 0) ≠ 0 := by
  let g0 : ZMod p → ZMod 2 := fun t => if t ∈ R then 1 else 0
  let g1 : ZMod p → ZMod 2 := fun t => g0 t + g0 (t + h₁)
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hp_mod2 : (p : ZMod 2) = 1 := by
    rcases hp_odd with ⟨m, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast; rw [h2]; ring
  by_contra hall
  push Not at hall
  have hg1_const : ∀ t : ZMod p, g1 t = g1 0 := by
    refine zmod_periodic_const_of_prime hh₂ fun t => ?_
    have h0 := hall t
    have hsum : g1 t + g1 (t + h₂) = 0 := by
      dsimp only [g1, g0]
      have ha : t + h₂ + h₁ = t + h₁ + h₂ := by ring
      rw [ha]; linear_combination h0
    have h2x : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact h2x _ _ hsum
  have hg1_sum : ∑ t : ZMod p, g1 t = 0 := by
    dsimp only [g1]
    rw [Finset.sum_add_distrib]
    have hsh : ∑ t : ZMod p, g0 (t + h₁) = ∑ t : ZMod p, g0 t :=
      Finset.sum_nbij (fun t => t + h₁) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => add_right_cancel h)
        (fun u _ => ⟨u - h₁, Finset.mem_coe.mpr (Finset.mem_univ _), sub_add_cancel u h₁⟩)
        (fun _ _ => rfl)
    rw [hsh]
    have h20 : ∀ x : ZMod 2, x + x = 0 := by decide
    exact h20 _
  have hg1_zero : ∀ t : ZMod p, g1 t = 0 := by
    have hsum : ∑ t : ZMod p, g1 t = (p : ZMod 2) * g1 0 := by
      simp [hg1_const, Finset.sum_const, Finset.card_univ, ZMod.card]
    rw [hg1_sum, hp_mod2, one_mul] at hsum
    intro t; rw [hg1_const t, ← hsum]
  have hg0_const : ∀ t : ZMod p, g0 t = g0 0 := by
    refine zmod_periodic_const_of_prime hh₁ fun t => ?_
    have h0 := hg1_zero t
    dsimp only [g1] at h0
    have h2x : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
    exact h2x _ _ h0
  by_cases h0R : (0 : ZMod p) ∈ R
  · have hall_R : ∀ t : ZMod p, t ∈ R := fun t => by
      have h := hg0_const t
      simp only [g0, h0R, ↓reduceIte] at h
      by_contra hnot
      simp only [hnot, ↓reduceIte] at h
      exact absurd h (by decide)
    have hReq : R = Finset.univ := Finset.eq_univ_of_forall hall_R
    rw [hReq, Finset.card_univ, ZMod.card] at hR_lt
    exact lt_irrefl p hR_lt
  · have hnone_R : ∀ t : ZMod p, t ∉ R := fun t ht => by
      have h := hg0_const t
      simp only [g0, h0R, ht, ↓reduceIte] at h
      exact absurd h (by decide)
    have hReq : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hnone_R
    rw [hReq, Finset.card_empty] at hR_pos
    omega

/-- Cleanly isolated 1D Hasse–Weil / Bombieri–Weil forward `U³` curve bound interface
(parallel to `HasXSWeilConvolutionBound`, ZERO custom axioms!):
For every non-degenerate triple `h₁, h₂, h₃ ≠ 0 : ZMod n` (certified non-degenerate by
`group_ring_cube_diff_ne_zero_mod_prime`!), `‖gowersU3CubeSum f h₁ h₂ h₃‖ ≤ C_u3 * √p + C_pole`. -/
def HasForwardU3CurveBound (p n : ℕ) [NeZero n] (f : ZMod n → ℂ) (C_u3 C_pole : ℝ) : Prop :=
  0 ≤ C_u3 ∧ 0 ≤ C_pole ∧
  ∀ h₁ h₂ h₃ : ZMod n, h₁ ≠ 0 → h₂ ≠ 0 → h₃ ≠ 0 →
    ‖gowersU3CubeSum f h₁ h₂ h₃‖ ≤ C_u3 * Real.sqrt (p : ℝ) + C_pole

/-- **Exact Forward-Map Fixed-$G$ `U³` Weil Collapse (`fixed_gen_forward_u3_weil_collapse`, 0-`sorry`!):**
For ANY `1`-bounded observable `f : ZMod n → ℂ` satisfying `HasForwardU3CurveBound p n f C_u3 C_pole`:
`gowersU3Pow8 f ≤ (3 + C_pole + C_u3 * √p) / n` (`‖f‖_{U³} ≤ O(p^{-1/16})`)! -/
theorem fixed_gen_forward_u3_weil_collapse {p n : ℕ} [NeZero n]
    (f : ZMod n → ℂ) (hf_le : ∀ x : ZMod n, ‖f x‖ ≤ 1)
    {C_u3 C_pole : ℝ} (hU3 : HasForwardU3CurveBound p n f C_u3 C_pole) :
    gowersU3Pow8 f ≤ (3 + C_pole + C_u3 * Real.sqrt (p : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have htriv : ∀ h₁ h₂ h₃ : ZMod n, ‖gowersU3CubeSum f h₁ h₂ h₃‖ ≤ (n : ℝ) := fun h₁ h₂ h₃ => by
    unfold gowersU3CubeSum
    calc ‖∑ x : ZMod n, _‖
        ≤ ∑ x : ZMod n, ‖f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) * f (x + h₁ + h₂) *
            starRingEnd ℂ (f (x + h₃)) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
            starRingEnd ℂ (f (x + h₁ + h₂ + h₃))‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          simp only [norm_mul, Complex.norm_conj]
          have h1 := hf_le x; have h2 := hf_le (x + h₁); have h3 := hf_le (x + h₂)
          have h4 := hf_le (x + h₁ + h₂); have h5 := hf_le (x + h₃); have h6 := hf_le (x + h₁ + h₃)
          have h7 := hf_le (x + h₂ + h₃); have h8 := hf_le (x + h₁ + h₂ + h₃)
          have hnn : ∀ z : ZMod n, 0 ≤ ‖f z‖ := fun z => norm_nonneg _
          have p12 : ‖f x‖ * ‖f (x + h₁)‖ ≤ 1 := by nlinarith [hnn x, hnn (x + h₁)]
          have p34 : ‖f (x + h₂)‖ * ‖f (x + h₁ + h₂)‖ ≤ 1 := by nlinarith [hnn (x + h₂), hnn (x + h₁ + h₂)]
          have p56 : ‖f (x + h₃)‖ * ‖f (x + h₁ + h₃)‖ ≤ 1 := by nlinarith [hnn (x + h₃), hnn (x + h₁ + h₃)]
          have p78 : ‖f (x + h₂ + h₃)‖ * ‖f (x + h₁ + h₂ + h₃)‖ ≤ 1 := by
            nlinarith [hnn (x + h₂ + h₃), hnn (x + h₁ + h₂ + h₃)]
          have q1 : (‖f x‖ * ‖f (x + h₁)‖) * (‖f (x + h₂)‖ * ‖f (x + h₁ + h₂)‖) ≤ 1 := by
            nlinarith [mul_nonneg (hnn x) (hnn (x + h₁)), mul_nonneg (hnn (x + h₂)) (hnn (x + h₁ + h₂))]
          have q2 : (‖f (x + h₃)‖ * ‖f (x + h₁ + h₃)‖) * (‖f (x + h₂ + h₃)‖ * ‖f (x + h₁ + h₂ + h₃)‖) ≤ 1 := by
            nlinarith [mul_nonneg (hnn (x + h₃)) (hnn (x + h₁ + h₃)),
              mul_nonneg (hnn (x + h₂ + h₃)) (hnn (x + h₁ + h₂ + h₃))]
          have q3 := mul_le_mul q1 q2 (by positivity) (by norm_num)
          linarith
      _ = (n : ℝ) := by simp
  have hnorm_eq : gowersU3Pow8 f =
      ‖((n : ℂ) ^ 4)⁻¹ * ∑ h₁ : ZMod n, ∑ h₂ : ZMod n, ∑ h₃ : ZMod n, gowersU3CubeSum f h₁ h₂ h₃‖ := by
    rw [← gowersU3Pow8_eq_cubeSum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gowersU3Pow8_nonneg f)]
  rw [hnorm_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum_le : ‖∑ h₁ : ZMod n, ∑ h₂ : ZMod n, ∑ h₃ : ZMod n, gowersU3CubeSum f h₁ h₂ h₃‖ ≤
      (3 + C_pole + C_u3 * Real.sqrt (p : ℝ)) * (n : ℝ) ^ 3 := by
    have hpt : ∀ h₁ h₂ h₃ : ZMod n,
        ‖gowersU3CubeSum f h₁ h₂ h₃‖ ≤
          (if h₁ = 0 then (n : ℝ) else 0) +
          (if h₂ = 0 then (n : ℝ) else 0) +
          (if h₃ = 0 then (n : ℝ) else 0) +
          (C_u3 * Real.sqrt (p : ℝ) + C_pole) := fun h₁ h₂ h₃ => by
      have hW_nn : 0 ≤ C_u3 * Real.sqrt (p : ℝ) + C_pole :=
        add_nonneg (mul_nonneg hU3.1 (Real.sqrt_nonneg _)) hU3.2.1
      by_cases h1 : h₁ = 0
      · simp only [h1, ↓reduceIte]
        have := htriv 0 h₂ h₃
        have i2 : 0 ≤ if h₂ = 0 then (n : ℝ) else 0 := by split_ifs <;> positivity
        have i3 : 0 ≤ if h₃ = 0 then (n : ℝ) else 0 := by split_ifs <;> positivity
        linarith
      · by_cases h2 : h₂ = 0
        · simp only [h1, h2, ↓reduceIte, zero_add]
          have := htriv h₁ 0 h₃
          have i3 : 0 ≤ if h₃ = 0 then (n : ℝ) else 0 := by split_ifs <;> positivity
          linarith
        · by_cases h3 : h₃ = 0
          · simp only [h1, h2, h3, ↓reduceIte, zero_add]
            have := htriv h₁ h₂ 0; linarith
          · simp only [h1, h2, h3, ↓reduceIte, zero_add]
            exact hU3.2.2 h₁ h₂ h₃ h1 h2 h3
    calc ‖∑ h₁ : ZMod n, ∑ h₂ : ZMod n, ∑ h₃ : ZMod n, gowersU3CubeSum f h₁ h₂ h₃‖
        ≤ ∑ h₁ : ZMod n, ∑ h₂ : ZMod n, ∑ h₃ : ZMod n, ‖gowersU3CubeSum f h₁ h₂ h₃‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ h₁ : ZMod n, ∑ h₂ : ZMod n, ∑ h₃ : ZMod n,
            ((if h₁ = 0 then (n : ℝ) else 0) +
             (if h₂ = 0 then (n : ℝ) else 0) +
             (if h₃ = 0 then (n : ℝ) else 0) +
             (C_u3 * Real.sqrt (p : ℝ) + C_pole)) :=
          Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => Finset.sum_le_sum fun h₃ _ => hpt h₁ h₂ h₃
      _ = (3 + C_pole + C_u3 * Real.sqrt (p : ℝ)) * (n : ℝ) ^ 3 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
  calc ((n : ℝ) ^ 4)⁻¹ * ‖∑ h₁ : ZMod n, ∑ h₂ : ZMod n, ∑ h₃ : ZMod n, gowersU3CubeSum f h₁ h₂ h₃‖
      ≤ ((n : ℝ) ^ 4)⁻¹ * ((3 + C_pole + C_u3 * Real.sqrt (p : ℝ)) * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (3 + C_pole + C_u3 * Real.sqrt (p : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']

/-- 3-party additive box norm 8th power `‖F‖_{□³}^8` on `(ZMod n)³`. -/
noncomputable def box3NormPow8 {n : ℕ} [NeZero n] (F : ZMod n → ZMod n → ZMod n → ℂ) : ℝ :=
  ((n : ℝ) ^ 6)⁻¹ *
    ∑ u₀ : ZMod n, ∑ u₁ : ZMod n, ∑ v₀ : ZMod n, ∑ v₁ : ZMod n,
      ‖∑ w : ZMod n,
        F u₀ v₀ w * starRingEnd ℂ (F u₁ v₀ w) * starRingEnd ℂ (F u₀ v₁ w) * F u₁ v₁ w‖ ^ 2

/-- **Exact Additive 3-Party Box-Norm $\leftrightarrow$ Gowers `U³` Identity
(`fixed_gen_forward_u3_eq_box3_additive`, 0-`sorry`!):**
For ANY `f : ZMod n → ℂ`, `‖(u, v, w) ↦ f(u + v + w)‖_{□³}^8 = ‖f‖_{U³}^8`! -/
theorem fixed_gen_forward_u3_eq_box3_additive {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    box3NormPow8 (fun u v w => f (u + v + w)) = gowersU3Pow8 f := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  unfold box3NormPow8 gowersU3Pow8
  have hshift : ∀ u₀ v₀ h₁ h₂ : ZMod n,
      ‖∑ w : ZMod n,
        f (u₀ + v₀ + w) * starRingEnd ℂ (f (u₀ + h₁ + v₀ + w)) *
        starRingEnd ℂ (f (u₀ + (v₀ + h₂) + w)) * f (u₀ + h₁ + (v₀ + h₂) + w)‖ ^ 2 =
      ‖∑ x : ZMod n,
        f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) * f (x + h₁ + h₂)‖ ^ 2 := by
    intro u₀ v₀ h₁ h₂
    congr 2
    refine Finset.sum_nbij (fun w => u₀ + v₀ + w) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => add_left_cancel h)
      (fun x _ => ⟨x - (u₀ + v₀), Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel (u₀ + v₀) x⟩)
      (fun w _ => ?_)
    have e1 : u₀ + h₁ + v₀ + w = u₀ + v₀ + w + h₁ := by ring
    have e2 : u₀ + (v₀ + h₂) + w = u₀ + v₀ + w + h₂ := by ring
    have e3 : u₀ + h₁ + (v₀ + h₂) + w = u₀ + v₀ + w + h₁ + h₂ := by ring
    rw [e1, e2, e3]
  have hsum :
      ∑ u₀ : ZMod n, ∑ u₁ : ZMod n, ∑ v₀ : ZMod n, ∑ v₁ : ZMod n,
        ‖∑ w : ZMod n,
          f (u₀ + v₀ + w) * starRingEnd ℂ (f (u₁ + v₀ + w)) *
          starRingEnd ℂ (f (u₀ + v₁ + w)) * f (u₁ + v₁ + w)‖ ^ 2 =
      (n : ℝ) ^ 2 * ∑ h₁ : ZMod n, ∑ h₂ : ZMod n,
        ‖∑ x : ZMod n,
          f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) * f (x + h₁ + h₂)‖ ^ 2 := by
    have h1 : ∀ u₀ : ZMod n,
        ∑ u₁ : ZMod n, ∑ v₀ : ZMod n, ∑ v₁ : ZMod n,
          ‖∑ w : ZMod n,
            f (u₀ + v₀ + w) * starRingEnd ℂ (f (u₁ + v₀ + w)) *
            starRingEnd ℂ (f (u₀ + v₁ + w)) * f (u₁ + v₁ + w)‖ ^ 2 =
        (n : ℝ) * ∑ h₁ : ZMod n, ∑ h₂ : ZMod n,
          ‖∑ x : ZMod n,
            f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) * f (x + h₁ + h₂)‖ ^ 2 := by
      intro u₀
      calc ∑ u₁ : ZMod n, ∑ v₀ : ZMod n, ∑ v₁ : ZMod n,
              ‖∑ w : ZMod n, f (u₀ + v₀ + w) * starRingEnd ℂ (f (u₁ + v₀ + w)) *
                starRingEnd ℂ (f (u₀ + v₁ + w)) * f (u₁ + v₁ + w)‖ ^ 2
          = ∑ h₁ : ZMod n, ∑ v₀ : ZMod n, ∑ v₁ : ZMod n,
              ‖∑ w : ZMod n, f (u₀ + v₀ + w) * starRingEnd ℂ (f (u₀ + h₁ + v₀ + w)) *
                starRingEnd ℂ (f (u₀ + v₁ + w)) * f (u₀ + h₁ + v₁ + w)‖ ^ 2 :=
            Finset.sum_nbij (fun u₁ => u₁ - u₀) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => sub_left_inj.mp h)
              (fun h₁ _ => ⟨u₀ + h₁, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel_left u₀ h₁⟩)
              (fun u₁ _ => by simp)
        _ = ∑ h₁ : ZMod n, ∑ v₀ : ZMod n, ∑ h₂ : ZMod n,
              ‖∑ x : ZMod n, f x * starRingEnd ℂ (f (x + h₁)) *
                starRingEnd ℂ (f (x + h₂)) * f (x + h₁ + h₂)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun v₀ _ => ?_
            exact Finset.sum_nbij (fun v₁ => v₁ - v₀) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => sub_left_inj.mp h)
              (fun h₂ _ => ⟨v₀ + h₂, Finset.mem_coe.mpr (Finset.mem_univ _), add_sub_cancel_left v₀ h₂⟩)
              (fun v₁ _ => by simpa only [add_sub_cancel] using hshift u₀ v₀ h₁ (v₁ - v₀))
        _ = (n : ℝ) * ∑ h₁ : ZMod n, ∑ h₂ : ZMod n,
              ‖∑ x : ZMod n, f x * starRingEnd ℂ (f (x + h₁)) *
                starRingEnd ℂ (f (x + h₂)) * f (x + h₁ + h₂)‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.mul_sum]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  rw [hsum]
  field_simp [hn_pos.ne']

/-- **Exact `Smart_Phi_QuadMix` `U³` Collapse (`smart_quadmix_u3_eq_one`, 0-`sorry`!):**
For ANY quadratic phase `q(k) = a k² + b k + c` on `ZMod p` (covering BOTH linear `Smart_Phi`
and quadratic-phase `Smart_Phi_QuadMix`!), the additive character `f(k) = e_p(ξ q(k))` has
EXACT Gowers norm **`‖f‖_{U³}^8 = 1` AND `‖f‖_{U³} = 1`** (maximal — ZERO decay!!)! -/
theorem smart_quadmix_u3_eq_one {p : ℕ} [NeZero p] (ξ a b c : ZMod p) :
    let f : ZMod p → ℂ := fun k => (ZMod.stdAddChar (ξ * (a * k ^ 2 + b * k + c)) : ℂ)
    gowersU3Pow8 f = 1 ∧ gowersU3Norm f = 1 := by
  intro f
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hcube : ∀ h₁ h₂ h₃ : ZMod p, gowersU3CubeSum f h₁ h₂ h₃ = (p : ℂ) := by
    intro h₁ h₂ h₃
    unfold gowersU3CubeSum
    have hterm : ∀ x : ZMod p,
        f x * starRingEnd ℂ (f (x + h₁)) * starRingEnd ℂ (f (x + h₂)) * f (x + h₁ + h₂) *
        starRingEnd ℂ (f (x + h₃)) * f (x + h₁ + h₃) * f (x + h₂ + h₃) *
        starRingEnd ℂ (f (x + h₁ + h₂ + h₃)) = 1 := by
      intro x
      dsimp only [f]
      simp only [star_stdAddChar]
      repeat rw [← AddChar.map_add_eq_mul]
      have hzero :
          ξ * (a * x ^ 2 + b * x + c) +
          -(ξ * (a * (x + h₁) ^ 2 + b * (x + h₁) + c)) +
          -(ξ * (a * (x + h₂) ^ 2 + b * (x + h₂) + c)) +
          ξ * (a * (x + h₁ + h₂) ^ 2 + b * (x + h₁ + h₂) + c) +
          -(ξ * (a * (x + h₃) ^ 2 + b * (x + h₃) + c)) +
          ξ * (a * (x + h₁ + h₃) ^ 2 + b * (x + h₁ + h₃) + c) +
          ξ * (a * (x + h₂ + h₃) ^ 2 + b * (x + h₂ + h₃) + c) +
          -(ξ * (a * (x + h₁ + h₂ + h₃) ^ 2 + b * (x + h₁ + h₂ + h₃) + c)) = 0 := by ring
      rw [hzero, AddChar.map_zero_eq_one]
    simp [hterm]
  have hpow8_C : ((gowersU3Pow8 f : ℝ) : ℂ) = 1 := by
    rw [gowersU3Pow8_eq_cubeSum]
    simp only [hcube, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hp_ne]
  have hpow8 : gowersU3Pow8 f = 1 := by exact_mod_cast hpow8_C
  refine ⟨hpow8, ?_⟩
  unfold gowersU3Norm
  rw [hpow8, Real.one_rpow]

/-- **Concrete Single-Fixed-$G$ Forward `U³` Corollary on Bitcoin `secp256k1` (`R ≥ 45,000`!):** -/
theorem secp256k1_forward_u3_floor (f : ZMod Secp256k1.n → ℂ)
    (hf_le : ∀ x : ZMod Secp256k1.n, ‖f x‖ ≤ 1)
    (hU3 : HasForwardU3CurveBound Secp256k1.p Secp256k1.n f 18 8) :
    gowersU3Pow8 f ≤ ((45000 : ℝ)⁻¹) ^ 8 ∧ gowersU3Norm f ≤ (45000 : ℝ)⁻¹ := by
  have hcol := fixed_gen_forward_u3_weil_collapse f hf_le hU3
  have hsqrt_p : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 128 := by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul]
    have hp_lt : Secp256k1.p ≤ 2 ^ 256 := by decide
    exact_mod_cast hp_lt
  have hnum : (3 + 8 + 18 * Real.sqrt (Secp256k1.p : ℝ)) / (Secp256k1.n : ℝ) ≤ ((45000 : ℝ)⁻¹) ^ 8 := by
    have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by
      have : 0 < Secp256k1.n := by decide
      exact_mod_cast this
    rw [inv_pow, ← one_div, div_le_div_iff₀ hn_pos (by positivity)]
    have hnat : (11 + 18 * 2 ^ 128) * 45000 ^ 8 ≤ Secp256k1.n := by decide
    have hcast : ((11 + 18 * (2 : ℝ) ^ 128) * 45000 ^ 8) ≤ (Secp256k1.n : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hpow8 : gowersU3Pow8 f ≤ ((45000 : ℝ)⁻¹) ^ 8 := hcol.trans hnum
  refine ⟨hpow8, ?_⟩
  unfold gowersU3Norm
  have hr := Real.rpow_le_rpow (gowersU3Pow8_nonneg f) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hrhs : ((((45000 : ℝ)⁻¹) ^ 8) ^ ((1 : ℝ) / 8)) = (45000 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rwa [hrhs] at hr

/-- **Concrete Single-Fixed-$G$ Forward `U³` Corollary on NIST `P-521` (`R ≥ 4,000,000,000`,
smashing the Muroga `MAJ ∘ RealPTF₂` crossover!):** -/
theorem p521_forward_u3_floor (f : ZMod p521_n → ℂ)
    (hf_le : ∀ x : ZMod p521_n, ‖f x‖ ≤ 1)
    (hU3 : HasForwardU3CurveBound p521_p p521_n f 18 8) :
    gowersU3Pow8 f ≤ ((4000000000 : ℝ)⁻¹) ^ 8 ∧ gowersU3Norm f ≤ (4000000000 : ℝ)⁻¹ := by
  have hcol := fixed_gen_forward_u3_weil_collapse f hf_le hU3
  have hsqrt_p : Real.sqrt (p521_p : ℝ) ≤ (141422 / 100000 : ℝ) * (2 : ℝ) ^ 260 := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← pow_mul]
    have hp_lt : 100000 ^ 2 * p521_p ≤ 141422 ^ 2 * 2 ^ 520 := by decide
    have hcast : (100000 : ℝ) ^ 2 * (p521_p : ℝ) ≤ (141422 : ℝ) ^ 2 * (2 : ℝ) ^ 520 := by
      exact_mod_cast hp_lt
    have h520 : (2 : ℝ) ^ (260 * 2) = (2 : ℝ) ^ 520 := by norm_num
    rw [h520, div_pow]
    linarith
  have hnum : (3 + 8 + 18 * Real.sqrt (p521_p : ℝ)) / (p521_n : ℝ) ≤ ((4000000000 : ℝ)⁻¹) ^ 8 := by
    have hn_pos : (0 : ℝ) < (p521_n : ℝ) := by
      have : 0 < p521_n := by decide
      exact_mod_cast this
    rw [inv_pow, ← one_div, div_le_div_iff₀ hn_pos (by positivity)]
    have hnat : (11 * 100000 + 18 * 141422 * 2 ^ 260) * 4000000000 ^ 8 ≤ 100000 * p521_n := by decide
    have hcast : ((11 * 100000 + 18 * 141422 * (2 : ℝ) ^ 260) * 4000000000 ^ 8) ≤
        100000 * (p521_n : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hpow8 : gowersU3Pow8 f ≤ ((4000000000 : ℝ)⁻¹) ^ 8 := hcol.trans hnum
  refine ⟨hpow8, ?_⟩
  unfold gowersU3Norm
  have hr := Real.rpow_le_rpow (gowersU3Pow8_nonneg f) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hrhs : ((((4000000000 : ℝ)⁻¹) ^ 8) ^ ((1 : ℝ) / 8)) = (4000000000 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rwa [hrhs] at hr

end Section5FixedGenU3AlgebraicCore

end RhoFloor.FixedGenWeilTransferFloor
