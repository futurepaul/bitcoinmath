module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521EndomorphismAndIsogenyRigidity
public import RhoFloor.ERHLittlewoodBachClosure
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unconditional Dec-2026 Subexponential `L[1/2, c]` Margin & GLV-Splitting Rigidity (`NIST P-521` vs `secp256k1`)

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
formalizes the exact algebraic and analytic asymmetry between **`NIST P-521`** and **`secp256k1`**
under the late-2026 subexponential `L[1/2, c]` classical ECDLP algorithms (Kaiyi Zhang
`hexagon:2612.02490v1` `L_q[1/2, √12]`, Miller / Chai–Fan `j = 0` GLV `L_p[1/2, √6]`, and
Eike Kiltz `hexagon:2612.03048v1` `L_q[1/2, 2]`):

1. **Exact `secp256k1` `ℤ[ζ₃]` GLV Norm-Splitting Witness (`secp256k1_glv_norm_splitting`):**
   Exhibits the explicit short Gaussian/Eisenstein factor
   `π = u + v ω ∈ QuadOrder 3` (`u < 2^126`, `v < 2^128`) satisfying
   `π * π.conj = Secp256k1.n`, `N(π) = Secp256k1.n`, and the GLV lattice relation
   `(u : ZMod Secp256k1.n) = v * λ`, paired with the degree-1 non-scalar unit `ω ∈ QuadOrder 3`
   that powers the `j = 0` 2D-sphere `c ↦ c / √2` speedup (`√12 → √6`, and hypothetically `2 → √2`).
2. **Unconditional `NIST P-521` `End(E) = ℤ[Frob]` & Exact 4-Element Norm-`n` Rigidity:**
   * `p521_endomorphism_ring_eq_Z_frob`: because `NIST P-521` has exact conductor `f = 1`
     (`p521_frobenius.im = 1`), EVERY endomorphism `α ∈ 𝒪_{K₅₂₁}` lies in `ℤ[Frob]`,
     `α = (α.re - α.im * ((t - 1)/2)) + α.im * Frob`, leaving zero non-Frobenius GLV generators.
   * `p521_norm_eq_n_iff_frob_sub_one`: the **ONLY** elements `α ∈ 𝒪_{K₅₂₁}` of norm `p521_n`
     are the four trivial Frobenius associates `±(Frob - 1)` and `±(conj(Frob) - 1)` — completely
     blocking any short 2D splitting `n = N(u + v φ)` over a bounded-degree endomorphism `φ`!
3. **Verified Real-Analytic `L[1/2, c]` Balancing & Concrete Leading-Term Margins:**
   * `lhalf_balancing_am_gm`: exact AM–GM balancing identity
     `κ * n / d + (d / 2) * log₂ n ≥ √(2 κ) * √(n * log₂ n)` unifying `κ = 6` (`√12`),
     `κ = 3` (`√6`), `κ = 2` (`2`), and `κ = 1` (`√2`).
   * `secp256k1_Lhalf_leading_bounds`: bare leading-term upper bounds on `secp256k1` —
     `Lhalf 2 Secp256k1.n < 2 ^ 88` (Kiltz `c = 2`),
     `Lhalf (√6) Secp256k1.n < 2 ^ 108` (GLV `c = √6`),
     `Lhalf (√2) Secp256k1.n < 2 ^ 62` (hypothetical GLV + Kiltz `c = √2`).
   * `p384_Lhalf_leading_upper`: for ANY 384-bit curve order `N ≤ 2 ^ 384` (e.g. `NIST P-384`),
     `Lhalf 2 N < 2 ^ 112` (also below 128-bit security in leading term).
   * `p521_Lhalf_leading_lower_bounds`: on literal `NIST P-521`,
     **`2 ^ 133 < Lhalf 2 p521_n`** (stays strictly above 128-bit classical security even in the
     bare leading term before any `2^{O(√n)}` hidden work!),
     **`2 ^ 230 < Lhalf (√12) p521_n`**, and
     **`2 ^ 45 * Lhalf 2 Secp256k1.n < Lhalf 2 p521_n`** (`> 45`-bit leading-term advantage over
     `secp256k1` at `c = 2`).

Note on mathematical honesty: `Lhalf c N` measures the **bare asymptotic leading term**
`exp(c * √(ln N * ln ln N))` and omits the algorithm-dependent sub-leading `2^{O(√(log N))}` hidden
overhead factors (which currently keep Pollard's `ρ` faster on 256-bit curves in practice).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option exponentiation.threshold 2048

namespace RhoFloor.P521SubexponentialAndGLVSplittingRigidity

open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.XedniLiftingAndERHRigidity
open RhoFloor.P521EndomorphismAndIsogenyRigidity
open RhoFloor.ERHLittlewoodBachClosure

/-! ## Section 1: Explicit `secp256k1` `ℤ[ζ₃]` GLV Norm Splitting `n_secp = π · π̄` -/

/-- Short real coordinate `u < 2^126` of the `ℤ[ζ₃]` norm-`Secp256k1.n` factor `π = u + v ω`. -/
def secp256k1_glv_u : ℕ :=
  64502973549206556628585045361533709077

/-- Short imaginary coordinate `v < 2^128` of the `ℤ[ζ₃]` norm-`Secp256k1.n` factor `π = u + v ω`. -/
def secp256k1_glv_v : ℕ :=
  303414439467246543595250775667605759171

/-- Explicit short Eisenstein factor `π = ⟨u, v⟩ ∈ QuadOrder 3` with `π * π̄ = Secp256k1.n`. -/
def secp256k1_glv_pi : QuadOrder 3 :=
  ⟨(secp256k1_glv_u : ℤ), (secp256k1_glv_v : ℤ)⟩

/-- **Explicit `secp256k1` GLV Splitting Witness (`j = 0`, `D_K = -3`):**
`Secp256k1.n` splits in `QuadOrder 3 = ℤ[ζ₃]` as `π * π̄ = Secp256k1.n` with `u < 2^126`,
`v < 2^128`, exact GLV congruence `u ≡ v * λ (mod Secp256k1.n)`, and degree-1 non-scalar unit
`ω ∈ QuadOrder 3` — the exact algebraic structure enabling the `j = 0` GLV `c ↦ c / √2` speedup. -/
theorem secp256k1_glv_norm_splitting :
    secp256k1_glv_pi * secp256k1_glv_pi.conj = (Secp256k1.n : QuadOrder 3) ∧
    QuadOrder.quadNormNat 3 secp256k1_glv_pi = Secp256k1.n ∧
    secp256k1_glv_u < 2 ^ 126 ∧
    secp256k1_glv_v < 2 ^ 128 ∧
    (secp256k1_glv_u : ZMod Secp256k1.n) =
      (secp256k1_glv_v : ZMod Secp256k1.n) * (secp256k1_glv_lambda : ZMod Secp256k1.n) ∧
    (secp256k1_glv_omega.im ≠ 0 ∧ QuadOrder.quadNormNat 3 secp256k1_glv_omega = 1) := by
  have hnorm_int : QuadOrder.quadNorm 3 secp256k1_glv_pi = (Secp256k1.n : ℤ) := by
    unfold QuadOrder.quadNorm quadC secp256k1_glv_pi secp256k1_glv_u secp256k1_glv_v
      Secp256k1.n
    norm_num
  have hmul : secp256k1_glv_pi * secp256k1_glv_pi.conj = (Secp256k1.n : QuadOrder 3) := by
    rw [QuadOrder.mul_conj_eq_norm, hnorm_int, QuadOrder.intCast_eq, QuadOrder.natCast_eq]
  have hnorm_nat : QuadOrder.quadNormNat 3 secp256k1_glv_pi = Secp256k1.n := by
    unfold QuadOrder.quadNormNat
    rw [hnorm_int]
    exact Int.toNat_natCast Secp256k1.n
  have hcong : (secp256k1_glv_u : ZMod Secp256k1.n) =
      (secp256k1_glv_v : ZMod Secp256k1.n) * (secp256k1_glv_lambda : ZMod Secp256k1.n) := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    unfold secp256k1_glv_u secp256k1_glv_v secp256k1_glv_lambda Secp256k1.n
    norm_num
  refine ⟨hmul, hnorm_nat, by unfold secp256k1_glv_u; norm_num, by unfold secp256k1_glv_v; norm_num,
    hcong, secp256k1_glv_endomorphism_contrast.1, secp256k1_glv_endomorphism_contrast.2.1⟩

/-! ## Section 2: Unconditional `NIST P-521` `End(E) = ℤ[Frob]` & Exact 4-Element Norm-`n` Rigidity -/

/-- **Unconditional `End(E_{P-521}) = ℤ[Frob]` Decomposition (`f = 1`):**
Because `NIST P-521` has exact CM conductor `f = 1`, `p521_frobenius.im = 1`, so EVERY element
`α ∈ 𝒪_{K₅₂₁} = QuadOrder p521_cm_disc` is a plain `ℤ`-linear combination of `1` and `Frob`.
In particular, there is NO non-Frobenius generator of `End(E_{P-521})` above `ℤ[Frob]` (unlike
`secp256k1`, where `ζ₃ ∈ ℤ[ζ₃] \ ℤ[Frob]` has index `f_secp ≈ 2^127` and degree `1`). -/
theorem p521_endomorphism_ring_eq_Z_frob (α : QuadOrder p521_cm_disc) :
    α = ((α.re - α.im * ((P521EndomorphismAndIsogenyRigidity.p521_trace - 1) / 2) : ℤ) :
          QuadOrder p521_cm_disc) +
        (α.im : QuadOrder p521_cm_disc) * p521_frobenius := by
  ext
  · simp [QuadOrder.intCast_eq, p521_frobenius]
  · simp [QuadOrder.intCast_eq, p521_frobenius]

private theorem p521_four_n_lt_four_disc : 4 * p521_n < 4 * p521_cm_disc := by
  have hDgt : 2 ^ 522 < p521_cm_disc :=
    (p521_exact_conductor_one (D_K := p521_cm_disc) (f := 1) (by ring)).2.2
  have hnlt : p521_n < 2 ^ 521 := by
    have h1 : p521_n < p521_p := by decide
    have h2 : p521_p < 2 ^ 521 := by unfold p521_p; exact Nat.sub_lt (by positivity) (by norm_num)
    omega
  omega

private theorem p521_four_n_sub_disc_eq_sq :
    4 * (p521_n : ℤ) - (p521_cm_disc : ℤ) =
      (P521EndomorphismAndIsogenyRigidity.p521_trace - 2) ^ 2 := by
  have hdisc : (p521_cm_disc : ℤ) =
      4 * (p521_p : ℤ) - P521EndomorphismAndIsogenyRigidity.p521_trace ^ 2 := by
    unfold p521_cm_disc P521EndomorphismAndIsogenyRigidity.p521_trace p521_p p521_n
    norm_num
  have ht : (p521_n : ℤ) = (p521_p : ℤ) + 1 - P521EndomorphismAndIsogenyRigidity.p521_trace := by
    unfold P521EndomorphismAndIsogenyRigidity.p521_trace
    ring
  nlinarith

private theorem p521_trace_odd :
    2 * ((P521EndomorphismAndIsogenyRigidity.p521_trace - 1) / 2) =
      P521EndomorphismAndIsogenyRigidity.p521_trace - 1 := by
  unfold P521EndomorphismAndIsogenyRigidity.p521_trace p521_p p521_n
  norm_num

/-- **HEADLINE — Exact 4-Element Classification of Norm-`p521_n` Elements in `𝒪_{K₅₂₁}`:**
In the entire endomorphism ring `𝒪_{K₅₂₁} = QuadOrder p521_cm_disc` of `NIST P-521`, an element
`α` has norm `p521_n` IF AND ONLY IF `α` is one of the four trivial Frobenius associates
`±(Frob - 1)` or `±(conj(Frob) - 1)`!
In particular:
* Every splitting `p521_n = N(α)` uses the trivial Frobenius-minus-1 map (which vanishes on
  `E(𝔽_p)` and has degree `> 2^520` for any non-scalar term),
* ZERO short 2D GLV splittings `u + v φ` (`|u|, |v| ≈ √n`, `deg(φ) = O(1)`) exist on `NIST P-521`! -/
theorem p521_norm_eq_n_iff_frob_sub_one (α : QuadOrder p521_cm_disc) :
    QuadOrder.quadNormNat p521_cm_disc α = p521_n ↔
      α = p521_frobenius - 1 ∨
      α = -(p521_frobenius - 1) ∨
      α = p521_frobenius.conj - 1 ∨
      α = -(p521_frobenius.conj - 1) := by
  have hD4 : p521_cm_disc % 4 = 3 := p521_cm_disc_mod_4
  constructor
  · intro hN
    have hN_int : QuadOrder.quadNorm p521_cm_disc α = (p521_n : ℤ) := by
      have hcast := QuadOrder.quadNormNat_cast hD4 α
      omega
    have h4 : 4 * (p521_n : ℤ) = (2 * α.re + α.im) ^ 2 + (p521_cm_disc : ℤ) * α.im ^ 2 := by
      have := QuadOrder.four_mul_quadNorm_eq hD4 α
      linarith
    have hb_ne : α.im ≠ 0 := by
      intro hb0
      rw [hb0] at h4
      have hsq : (p521_n : ℤ) = α.re ^ 2 := by linarith
      have hnat_sq : p521_n = α.re.natAbs * α.re.natAbs := by
        have h1 : (α.re.natAbs : ℤ) ^ 2 = α.re ^ 2 := Int.natAbs_sq α.re
        have h2 : (p521_n : ℤ) = ((α.re.natAbs * α.re.natAbs : ℕ) : ℤ) := by
          rw [Nat.cast_mul, ← sq, h1, hsq]
        exact_mod_cast h2
      have hprime : Nat.Prime p521_n := p521_n_prime
      rcases hprime.eq_one_or_self_of_dvd α.re.natAbs ⟨α.re.natAbs, hnat_sq⟩ with h1 | hself
      · rw [h1] at hnat_sq
        exact hprime.ne_one hnat_sq
      · rw [hself] at hnat_sq
        have hgt1 : 1 < p521_n := hprime.one_lt
        nlinarith
    have hb_lt2 : α.im ^ 2 < 4 := by
      by_contra hge
      push Not at hge
      have hsq_nonneg : 0 ≤ (2 * α.re + α.im) ^ 2 := sq_nonneg _
      have hD_pos : (0 : ℤ) < (p521_cm_disc : ℤ) := by
        have hDgt : 2 ^ 522 < p521_cm_disc :=
          (p521_exact_conductor_one (D_K := p521_cm_disc) (f := 1) (by ring)).2.2
        omega
      have hlt : 4 * (p521_n : ℤ) < 4 * (p521_cm_disc : ℤ) := by
        exact_mod_cast p521_four_n_lt_four_disc
      nlinarith
    have hb_sq_one : α.im ^ 2 = 1 := by
      have hpos : 0 < α.im ^ 2 := by positivity
      have hle : α.im ^ 2 ≤ 3 := by omega
      have hcases : α.im = 1 ∨ α.im = -1 := by
        by_contra h
        push Not at h
        have h2 : 2 ≤ α.im ∨ α.im ≤ -2 := by omega
        rcases h2 with h2 | h2 <;> nlinarith
      rcases hcases with h1 | h1 <;> rw [h1] <;> norm_num
    have hval_sq : (2 * α.re + α.im) ^ 2 =
        (P521EndomorphismAndIsogenyRigidity.p521_trace - 2) ^ 2 := by
      have hsub := p521_four_n_sub_disc_eq_sq
      rw [hb_sq_one] at h4
      linarith
    have hval : 2 * α.re + α.im = P521EndomorphismAndIsogenyRigidity.p521_trace - 2 ∨
        2 * α.re + α.im = -(P521EndomorphismAndIsogenyRigidity.p521_trace - 2) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hval_sq
    have hb_cases : α.im = 1 ∨ α.im = -1 := by
      have : α.im ^ 2 = 1 ^ 2 := by simpa using hb_sq_one
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    have h2u := p521_trace_odd
    rcases hb_cases with hb1 | hbm1
    · rcases hval with hv | hv
      · left
        ext <;> simp [p521_frobenius] <;> omega
      · right; right; right
        ext <;> simp [p521_frobenius, QuadOrder.conj] <;> omega
    · rcases hval with hv | hv
      · right; right; left
        ext <;> simp [p521_frobenius, QuadOrder.conj] <;> omega
      · right; left
        ext <;> simp [p521_frobenius] <;> omega
  · intro h
    have hfrob_n : QuadOrder.quadNormNat p521_cm_disc (p521_frobenius - 1) = p521_n := by
      unfold QuadOrder.quadNormNat
      rw [p521_frobenius_charpoly_and_norms.2.2]
      exact Int.toNat_natCast p521_n
    have hconj_sub : p521_frobenius.conj - 1 = (p521_frobenius - 1).conj := by
      ext
      · simp [QuadOrder.conj]; ring
      · simp [QuadOrder.conj]
    have hneg_norm : ∀ x : QuadOrder p521_cm_disc,
        QuadOrder.quadNormNat p521_cm_disc (-x) = QuadOrder.quadNormNat p521_cm_disc x := by
      intro x
      unfold QuadOrder.quadNormNat QuadOrder.quadNorm
      simp only [QuadOrder.neg_re, QuadOrder.neg_im]
      congr 1; ring
    have hconj_norm : ∀ x : QuadOrder p521_cm_disc,
        QuadOrder.quadNormNat p521_cm_disc x.conj = QuadOrder.quadNormNat p521_cm_disc x := by
      intro x
      unfold QuadOrder.quadNormNat
      rw [QuadOrder.quadNorm_conj]
    rcases h with rfl | rfl | rfl | rfl
    · exact hfrob_n
    · rw [hneg_norm]; exact hfrob_n
    · rw [hconj_sub, hconj_norm]; exact hfrob_n
    · rw [hneg_norm, hconj_sub, hconj_norm]; exact hfrob_n

/-! ## Section 3: Verified Real-Analytic `L[1/2, c]` Balancing & Concrete Security-Margin Bounds -/

/-- Standard subexponential complexity leading term
`L_N[1/2, c] = exp(c * √(ln N * ln ln N))`. -/
noncomputable def Lhalf (c : ℝ) (N : ℕ) : ℝ :=
  Real.exp (c * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))))

/-- **Exact AM–GM Balancing Lemma Behind Zhang (`√12`), GLV (`√6`), and Kiltz (`2`):**
Balancing `κ * n / d` (column/frequency exponent) against `(d / 2) * L` (row/interval exponent)
always achieves minimum `√(2 κ) * √(n * L)`:
* `κ = 6` (Zhang `Y^6 n^{d/2}`) → `√12`
* `κ = 3` (GLV 2D sphere `Y^3 n^{d/2}`) → `√6`
* `κ = 2` (Kiltz `E^4` complete sum `Y^2 n^{d/2}`) → `2`
* `κ = 1` (hypothetical GLV + Kiltz `Y^1 n^{d/2}`) → `√2`. -/
theorem lhalf_balancing_am_gm {κ n L d : ℝ}
    (hκ : 0 ≤ κ) (hn : 0 ≤ n) (hL : 0 ≤ L) (hd : 0 < d) :
    Real.sqrt (2 * κ) * Real.sqrt (n * L) ≤ κ * n / d + d / 2 * L := by
  have hprod : Real.sqrt (2 * κ) * Real.sqrt (n * L) = Real.sqrt (2 * κ * (n * L)) :=
    (Real.sqrt_mul (by positivity) (n * L)).symm
  rw [hprod]
  have hrhs_nonneg : 0 ≤ κ * n / d + d / 2 * L := by positivity
  rw [Real.sqrt_le_left hrhs_nonneg]
  have hsq : (κ * n / d + d / 2 * L) ^ 2 - 2 * κ * (n * L) =
      (κ * n / d - d / 2 * L) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg (κ * n / d - d / 2 * L)]

private theorem exp_pow_nat (x : ℝ) (k : ℕ) : (Real.exp x) ^ k = Real.exp ((k : ℝ) * x) := by
  rw [← Real.exp_nat_mul]

private theorem log_lt_of_pow_lt_exp_pow {x : ℝ} {a b : ℕ}
    (hx : 0 < x) (hb : 0 < b) (hpow : x ^ b < (Real.exp 1) ^ a) :
    Real.log x < (a : ℝ) / (b : ℝ) := by
  rw [Real.log_lt_iff_lt_exp hx]
  have hpos_b : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hexp : (Real.exp ((a : ℝ) / (b : ℝ))) ^ b = (Real.exp 1) ^ a := by
    rw [exp_pow_nat, exp_pow_nat]
    congr 1
    field_simp
  have hlt : x ^ b < (Real.exp ((a : ℝ) / (b : ℝ))) ^ b := by
    rw [hexp]; exact hpow
  exact lt_of_pow_lt_pow_left₀ b (le_of_lt (Real.exp_pos _)) hlt

private theorem lt_log_of_exp_pow_lt_pow {x : ℝ} {a b : ℕ}
    (hx : 0 < x) (hb : 0 < b) (hpow : (Real.exp 1) ^ a < x ^ b) :
    (a : ℝ) / (b : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  have hpos_b : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hexp : (Real.exp ((a : ℝ) / (b : ℝ))) ^ b = (Real.exp 1) ^ a := by
    rw [exp_pow_nat, exp_pow_nat]
    congr 1
    field_simp
  have hlt : (Real.exp ((a : ℝ) / (b : ℝ))) ^ b < x ^ b := by
    rw [hexp]; exact hpow
  exact lt_of_pow_lt_pow_left₀ b (le_of_lt hx) hlt

private theorem Lhalf_lt_two_pow_of_sq_lt {c : ℝ} {N k : ℕ}
    (hc : 0 ≤ c) (hN : 3 ≤ N)
    (hsq : c ^ 2 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) <
      ((k : ℝ) * Real.log 2) ^ 2) :
    Lhalf c N < (2 : ℝ) ^ k := by
  unfold Lhalf
  have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h2k, Real.exp_lt_exp]
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hprod_nonneg : 0 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by positivity
  have hsqrt_nonneg : 0 ≤ c * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    positivity
  have hrhs_nonneg : 0 ≤ (k : ℝ) * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hsq' : (c * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2 <
      ((k : ℝ) * Real.log 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod_nonneg]
    exact hsq
  nlinarith

private theorem two_pow_lt_Lhalf_of_sq_lt {c : ℝ} {N k : ℕ}
    (hc : 0 < c) (hN : 3 ≤ N)
    (hsq : ((k : ℝ) * Real.log 2) ^ 2 <
      c ^ 2 * (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) :
    (2 : ℝ) ^ k < Lhalf c N := by
  unfold Lhalf
  have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h2k, Real.exp_lt_exp]
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hprod_nonneg : 0 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by positivity
  have hlhs_nonneg : 0 ≤ (k : ℝ) * Real.log 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hrhs_nonneg : 0 ≤ c * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    positivity
  have hsq' : ((k : ℝ) * Real.log 2) ^ 2 <
      (c * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) ^ 2 := by
    rw [mul_pow c, Real.sq_sqrt hprod_nonneg]
    exact hsq
  nlinarith

private theorem log_secp256k1_n_bounds :
    Real.log (Secp256k1.n : ℝ) < 177.5 ∧
    Real.log (Real.log (Secp256k1.n : ℝ)) < 26 / 5 := by
  have hn_lt : Secp256k1.n < 2 ^ 256 := by unfold Secp256k1.n; norm_num
  have hn_pos : (0 : ℝ) < (Secp256k1.n : ℝ) := by
    have : 0 < Secp256k1.n := by unfold Secp256k1.n; norm_num
    exact_mod_cast this
  have hlog_lt : Real.log (Secp256k1.n : ℝ) < 177.5 := by
    have h1 : (Secp256k1.n : ℝ) < (2 : ℝ) ^ (256 : ℕ) := by exact_mod_cast hn_lt
    have h2 : Real.log (Secp256k1.n : ℝ) < Real.log ((2 : ℝ) ^ (256 : ℕ)) :=
      Real.log_lt_log hn_pos h1
    rw [Real.log_pow] at h2
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    push_cast at h2
    linarith
  have hlog_pos : 0 < Real.log (Secp256k1.n : ℝ) := by
    apply Real.log_pos
    have : 1 < Secp256k1.n := by unfold Secp256k1.n; norm_num
    exact_mod_cast this
  have hlog1775 : Real.log (177.5 : ℝ) < (26 : ℝ) / (5 : ℝ) := by
    apply log_lt_of_pow_lt_exp_pow (by norm_num) (by norm_num)
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (2.7182818283 : ℝ) ^ (26 : ℕ) < (Real.exp 1) ^ (26 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by omega)
    have hnum : (177.5 : ℝ) ^ (5 : ℕ) < (2.7182818283 : ℝ) ^ (26 : ℕ) := by norm_num
    linarith
  exact ⟨hlog_lt, lt_trans (Real.log_lt_log hlog_pos hlog_lt) hlog1775⟩

/-- **Verified Bare Leading-Term Upper Bounds on `secp256k1` (`L_n[1/2, c]`):**
1. Kiltz `2612.03048` (`c = 2`, arbitrary curves): **`Lhalf 2 Secp256k1.n < 2 ^ 88`**
   (40+ bits below 128-bit security in the bare leading term!).
2. Miller / Chai–Fan GLV (`c = √6`, `j = 0` curves): **`Lhalf (√6) Secp256k1.n < 2 ^ 108`**.
3. Hypothetical GLV + Kiltz (`c = √2`): **`Lhalf (√2) Secp256k1.n < 2 ^ 62`**. -/
theorem secp256k1_Lhalf_leading_bounds :
    Lhalf 2 Secp256k1.n < (2 : ℝ) ^ (88 : ℕ) ∧
    Lhalf (Real.sqrt 6) Secp256k1.n < (2 : ℝ) ^ (108 : ℕ) ∧
    Lhalf (Real.sqrt 2) Secp256k1.n < (2 : ℝ) ^ (62 : ℕ) := by
  have ⟨h1, h2⟩ := log_secp256k1_n_bounds
  have hn3 : 3 ≤ Secp256k1.n := by unfold Secp256k1.n; norm_num
  have hlog_pos : 0 < Real.log (Secp256k1.n : ℝ) := by
    apply Real.log_pos
    have : 1 < Secp256k1.n := by unfold Secp256k1.n; norm_num
    exact_mod_cast this
  have hll_pos : 0 < Real.log (Real.log (Secp256k1.n : ℝ)) := by
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have : (3 : ℝ) ≤ (Secp256k1.n : ℝ) := by exact_mod_cast hn3
    linarith [Real.exp_one_lt_d9]
  have hprod_lt : Real.log (Secp256k1.n : ℝ) * Real.log (Real.log (Secp256k1.n : ℝ)) <
      177.5 * (26 / 5) :=
    mul_lt_mul'' h1 h2 (le_of_lt hlog_pos) (le_of_lt hll_pos)
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  refine ⟨?_, ?_, ?_⟩
  · apply Lhalf_lt_two_pow_of_sq_lt (by norm_num) hn3
    have hnum : (2 : ℝ) ^ 2 * (177.5 * (26 / 5)) < (88 * 0.6931471803) ^ 2 := by norm_num
    have hmul : (88 * (0.6931471803 : ℝ)) ^ 2 < (88 * Real.log 2) ^ 2 := by nlinarith
    push_cast
    nlinarith
  · apply Lhalf_lt_two_pow_of_sq_lt (Real.sqrt_nonneg _) hn3
    rw [Real.sq_sqrt (by norm_num)]
    have hnum : (6 : ℝ) * (177.5 * (26 / 5)) < (108 * 0.6931471803) ^ 2 := by norm_num
    have hmul : (108 * (0.6931471803 : ℝ)) ^ 2 < (108 * Real.log 2) ^ 2 := by nlinarith
    push_cast
    nlinarith
  · apply Lhalf_lt_two_pow_of_sq_lt (Real.sqrt_nonneg _) hn3
    rw [Real.sq_sqrt (by norm_num)]
    have hnum : (2 : ℝ) * (177.5 * (26 / 5)) < (62 * 0.6931471803) ^ 2 := by norm_num
    have hmul : (62 * (0.6931471803 : ℝ)) ^ 2 < (62 * Real.log 2) ^ 2 := by nlinarith
    push_cast
    nlinarith

/-- **Verified 384-Bit (`NIST P-384`) Leading-Term Upper Bound at Kiltz `c = 2`:**
For ANY curve order `3 ≤ N ≤ 2 ^ 384` (including `NIST P-384`), the bare `L_N[1/2, 2]` leading
term ALREADY drops strictly below **`2 ^ 112`** (below 128-bit security!). -/
theorem p384_Lhalf_leading_upper {N : ℕ} (hN3 : 3 ≤ N) (hNle : N ≤ 2 ^ 384) :
    Lhalf 2 N < (2 : ℝ) ^ (112 : ℕ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_lt : Real.log (N : ℝ) < 267 := by
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (384 : ℕ) := by exact_mod_cast hNle
    have h2 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (384 : ℕ)) :=
      Real.log_le_log hNpos h1
    rw [Real.log_pow] at h2
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    push_cast at h2
    linarith
  have hlog_gt1 : 1 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hNpos]
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlog_gt1
  have hlog267 : Real.log (267 : ℝ) < (28 : ℝ) / (5 : ℝ) := by
    apply log_lt_of_pow_lt_exp_pow (by norm_num) (by norm_num)
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (2.7182818283 : ℝ) ^ (28 : ℕ) < (Real.exp 1) ^ (28 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by omega)
    have hnum : (267 : ℝ) ^ (5 : ℕ) < (2.7182818283 : ℝ) ^ (28 : ℕ) := by norm_num
    linarith
  have hll_lt : Real.log (Real.log (N : ℝ)) < 28 / 5 :=
    lt_trans (Real.log_lt_log (by linarith) hlog_lt) hlog267
  have hprod_lt : Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) < 267 * (28 / 5) :=
    mul_lt_mul'' hlog_lt hll_lt (by linarith) (le_of_lt hll_pos)
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  apply Lhalf_lt_two_pow_of_sq_lt (by norm_num) hN3
  have hnum : (2 : ℝ) ^ 2 * (267 * (28 / 5)) < (112 * 0.6931471803) ^ 2 := by norm_num
  have hmul : (112 * (0.6931471803 : ℝ)) ^ 2 < (112 * Real.log 2) ^ 2 := by nlinarith
  push_cast
  nlinarith

private theorem log_p521_n_lower_bounds :
    (361.12 : ℝ) < Real.log (p521_n : ℝ) ∧
    (53 : ℝ) / (9 : ℝ) < Real.log (Real.log (p521_n : ℝ)) := by
  have hnat : 1023 * 2 ^ 521 < 1024 * p521_n := by unfold p521_n; norm_num
  have hreal : (1023 : ℝ) / 1024 * (2 : ℝ) ^ (521 : ℕ) < (p521_n : ℝ) := by
    have h1 : ((1023 * 2 ^ 521 : ℕ) : ℝ) < ((1024 * p521_n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h1
    linarith
  have hlog_ratio : Real.log ((1024 : ℝ) / 1023) ≤ 1 / 1000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.add_one_le_exp ((1 : ℝ) / 1000)
    linarith
  have hlog_gt : (361.12 : ℝ) < Real.log (p521_n : ℝ) := by
    have h1 : Real.log ((1023 : ℝ) / 1024 * (2 : ℝ) ^ (521 : ℕ)) < Real.log (p521_n : ℝ) :=
      Real.log_lt_log (by positivity) hreal
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hinv : Real.log ((1023 : ℝ) / 1024) = -Real.log ((1024 : ℝ) / 1023) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv] at h1
    have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hlog361 : (53 : ℝ) / (9 : ℝ) < Real.log (361.12 : ℝ) := by
    apply lt_log_of_exp_pow_lt_pow (by norm_num) (by norm_num)
    have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpow : (Real.exp 1) ^ (53 : ℕ) < (2.7182818286 : ℝ) ^ (53 : ℕ) :=
      pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by omega)
    have hnum : (2.7182818286 : ℝ) ^ (53 : ℕ) < (361.12 : ℝ) ^ (9 : ℕ) := by norm_num
    linarith
  exact ⟨hlog_gt, lt_trans hlog361 (Real.log_lt_log (by norm_num) hlog_gt)⟩

/-- **HEADLINE — Verified Bare Leading-Term Lower Bounds on Literal `NIST P-521`:**
1. Kiltz `2612.03048` (`c = 2`, arbitrary curves): **`2 ^ 133 < Lhalf 2 p521_n`** —
   `NIST P-521` stays **strictly above 128-bit classical security** even in the bare leading term
   (before any `2^{O(√n)}` hidden constants!).
2. Zhang `2612.02490` (`c = √12`): **`2 ^ 230 < Lhalf (√12) p521_n`**.
3. Strict `> 45`-bit leading-term margin over `secp256k1` at `c = 2`:
   **`2 ^ 45 * Lhalf 2 Secp256k1.n < Lhalf 2 p521_n`**. -/
theorem p521_Lhalf_leading_lower_bounds :
    (2 : ℝ) ^ (133 : ℕ) < Lhalf 2 p521_n ∧
    (2 : ℝ) ^ (230 : ℕ) < Lhalf (Real.sqrt 12) p521_n ∧
    (2 : ℝ) ^ (45 : ℕ) * Lhalf 2 Secp256k1.n < Lhalf 2 p521_n := by
  have ⟨h1, h2⟩ := log_p521_n_lower_bounds
  have hn3 : 3 ≤ p521_n := by unfold p521_n; norm_num
  have hprod_gt : (361.12 : ℝ) * (53 / 9) <
      Real.log (p521_n : ℝ) * Real.log (Real.log (p521_n : ℝ)) :=
    mul_lt_mul'' h1 h2 (by norm_num) (by norm_num)
  have hl2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h133 : (2 : ℝ) ^ (133 : ℕ) < Lhalf 2 p521_n := by
    apply two_pow_lt_Lhalf_of_sq_lt (by norm_num) hn3
    have hnum : (133 * 0.6931471808 : ℝ) ^ 2 < (2 : ℝ) ^ 2 * (361.12 * (53 / 9)) := by norm_num
    have hmul : (133 * Real.log 2) ^ 2 < (133 * (0.6931471808 : ℝ)) ^ 2 := by
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    push_cast
    nlinarith
  have h230 : (2 : ℝ) ^ (230 : ℕ) < Lhalf (Real.sqrt 12) p521_n := by
    apply two_pow_lt_Lhalf_of_sq_lt (Real.sqrt_pos.mpr (by norm_num)) hn3
    rw [Real.sq_sqrt (by norm_num)]
    have hnum : (230 * 0.6931471808 : ℝ) ^ 2 < (12 : ℝ) * (361.12 * (53 / 9)) := by norm_num
    have hmul : (230 * Real.log 2) ^ 2 < (230 * (0.6931471808 : ℝ)) ^ 2 := by
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    push_cast
    nlinarith
  have hratio : (2 : ℝ) ^ (45 : ℕ) * Lhalf 2 Secp256k1.n < Lhalf 2 p521_n := by
    have hsecp : Lhalf 2 Secp256k1.n < (2 : ℝ) ^ (88 : ℕ) := secp256k1_Lhalf_leading_bounds.1
    have hpow : (2 : ℝ) ^ (45 : ℕ) * (2 : ℝ) ^ (88 : ℕ) = (2 : ℝ) ^ (133 : ℕ) := by ring
    have hmul : (2 : ℝ) ^ (45 : ℕ) * Lhalf 2 Secp256k1.n < (2 : ℝ) ^ (45 : ℕ) * (2 : ℝ) ^ (88 : ℕ) :=
      mul_lt_mul_of_pos_left hsecp (by positivity)
    linarith
  exact ⟨h133, h230, hratio⟩

/-! ## Section 4: Master Unconditional Shield 15 Theorem -/

/-- **MASTER SHIELD 15 — 100% Unconditional Dec-2026 Subexponential `L[1/2, c]` Margin &
GLV-Splitting Rigidity (`NIST P-521` vs `secp256k1`):**
Bundles:
1. Explicit `secp256k1` `ℤ[ζ₃]` short norm split `π * π̄ = Secp256k1.n` (`u < 2^126`, `v < 2^128`,
   `u ≡ v λ`, degree-1 unit `ω`),
2. Unconditional `NIST P-521` `End(E) = ℤ[Frob]` (`f = 1`) and exact 4-element classification of
   norm-`p521_n` elements (`±(Frob - 1)`, `±(conj(Frob) - 1)`), proving ZERO short GLV splittings
   and `deg(φ) > 2^520` for every non-scalar `φ ∈ 𝒪_{K₅₂₁} \ ℤ`,
3. Verified bare leading-term `L[1/2, c]` separation: `secp256k1` drops below `2^88` at Kiltz
   `c = 2` (`< 2^108` at GLV `√6`, `< 2^62` at `√2`), every 384-bit curve drops below `2^112` at
   `c = 2`, while **`NIST P-521` stays strictly above `2^133 > 2^128` at `c = 2`** (`> 2^230` at
   Zhang `√12`, and `> 2^45 ×` above `secp256k1` at `c = 2`). -/
abbrev P521Shield15Suite : Prop :=
  -- (1) Explicit secp256k1 ℤ[ζ₃] GLV norm splitting & degree-1 unit
  (secp256k1_glv_pi * secp256k1_glv_pi.conj = (Secp256k1.n : QuadOrder 3) ∧
    secp256k1_glv_u < 2 ^ 126 ∧ secp256k1_glv_v < 2 ^ 128 ∧
    (secp256k1_glv_u : ZMod Secp256k1.n) =
      (secp256k1_glv_v : ZMod Secp256k1.n) * (secp256k1_glv_lambda : ZMod Secp256k1.n)) ∧
  -- (2) Unconditional NIST P-521 End(E) = ℤ[Frob], deg > 2^520, & exact 4-element norm-n rigidity
  ((∀ α : QuadOrder p521_cm_disc,
      α = ((α.re - α.im * ((P521EndomorphismAndIsogenyRigidity.p521_trace - 1) / 2) : ℤ) :
            QuadOrder p521_cm_disc) +
          (α.im : QuadOrder p521_cm_disc) * p521_frobenius) ∧
    (∀ α : QuadOrder p521_cm_disc, α.im ≠ 0 → 2 ^ 520 < QuadOrder.quadNormNat p521_cm_disc α) ∧
    (∀ α : QuadOrder p521_cm_disc,
      QuadOrder.quadNormNat p521_cm_disc α = p521_n ↔
        α = p521_frobenius - 1 ∨ α = -(p521_frobenius - 1) ∨
        α = p521_frobenius.conj - 1 ∨ α = -(p521_frobenius.conj - 1))) ∧
  -- (3) Verified L[1/2, c] bare leading-term separation (P-521 > 2^133 vs secp256k1 < 2^88)
  ((Lhalf 2 Secp256k1.n < (2 : ℝ) ^ (88 : ℕ) ∧
    Lhalf (Real.sqrt 6) Secp256k1.n < (2 : ℝ) ^ (108 : ℕ) ∧
    Lhalf (Real.sqrt 2) Secp256k1.n < (2 : ℝ) ^ (62 : ℕ)) ∧
   (∀ N : ℕ, 3 ≤ N → N ≤ 2 ^ 384 → Lhalf 2 N < (2 : ℝ) ^ (112 : ℕ)) ∧
   ((2 : ℝ) ^ (133 : ℕ) < Lhalf 2 p521_n ∧
    (2 : ℝ) ^ (230 : ℕ) < Lhalf (Real.sqrt 12) p521_n ∧
    (2 : ℝ) ^ (45 : ℕ) * Lhalf 2 Secp256k1.n < Lhalf 2 p521_n))

theorem p521_subexponential_and_glv_splitting_rigidity : P521Shield15Suite := by
  have hsecp := secp256k1_glv_norm_splitting
  refine ⟨⟨hsecp.1, hsecp.2.2.1, hsecp.2.2.2.1, hsecp.2.2.2.2.1⟩,
    ⟨p521_endomorphism_ring_eq_Z_frob, p521_nonScalar_endo_deg_gt_2_pow_520,
      p521_norm_eq_n_iff_frob_sub_one⟩,
    ⟨secp256k1_Lhalf_leading_bounds, fun _ h3 hle => p384_Lhalf_leading_upper h3 hle,
      p521_Lhalf_leading_lower_bounds⟩⟩

end RhoFloor.P521SubexponentialAndGLVSplittingRigidity
