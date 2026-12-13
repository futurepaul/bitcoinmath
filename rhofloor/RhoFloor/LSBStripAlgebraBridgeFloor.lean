module

public import RhoFloor.StructuredScissorBridgeFloor

/-!
# Attacking Smuggler #1: Exact Birational `LSB` Strip Isomorphism, Arbitrary Low-Bit Oracles, Full-512-Bit Router Banks, and the `k = 128` Single-Strip Wall

Wave 20 (`RhoFloor.StructuredScissorBridgeFloor`) smashed the `k = 125` Boolean scissor-cut barrier
for every structured geometric and algebraic cut family (`k = 2^{120}` zero-tests, `k = 2^{124}` 1D
and `MSB` prefix cuts, `k = 2^{61}` 2D LTFs), isolating the lone remaining escape hatch on the
Algebraic–Boolean Suspension Bridge: **periodic `LSB` / `mod 2^k` "pasta-shredder" bit-extraction
cuts (`x.val.testBit j`)** past `k = 125`.

This module attacks Smuggler #1 directly inside his `LSB` pasta strips `x = 2^r q + r₀` — powered
directly by non-anomalousness `n ≠ p` — across four mathematically rigorous pillars:

1. **Section 1 (Pillar 1) — Exact Birational Strip Isomorphism (`x = M · q + r`) & Arbitrary
   Low-`r`-Bit Boolean Oracles (`k` Unbounded, e.g., `k = 2^{100}`):**
   * Formalizes Euclidean strip coordinates `stripQuot M x := ((x.val / M : ℕ) : ZMod p)` and
     `stripRem M x := x.val % M` for ANY modulus `M` coprime to `p` (instantiated to `M = 2^r` for
     every `r : ℕ` on odd prime `p`), proving the exact affine field identity
     `(M : ZMod p) * stripQuot M x + (stripRem M x : ZMod p) = x` and
     `stripQuot M x = (M : ZMod p)⁻¹ * (x - r₀)`.
   * Constructs the explicit `𝔽_p`-algebra automorphism `stripAlgEquiv` (`stripPullback` /
     `stripPushforward`, plus simultaneous 2D `stripAlgEquivXY`) showing that the stripped curve
     `y² = (M · q + r₀)³ + b` is affinely / birationally isomorphic to `y² = x³ + b` with
     **EXACT total-degree preservation (`deg_q = deg_x`, `stripPullback_totalDegree`,
     `stripPushforward_totalDegree`)**!
   * Proves the exact single-strip Lange–Winterhof obstruction in the stripped quotient coordinate
     `(q, y)` (`j0_single_lsb_strip_rat_bound_sharp`: `M₀ (M₀ - 1) ≤ 2 (n - 1) (6 D + 2)` on
     `n < p`, and `M₀ (M₀ - 3) ≤ 2 (n - 1) (6 D + 2)` on `n < 2p`).
   * Proves the **Low-`r`-Bit Arbitrary-Boolean-Oracle Theorem** (`LowBitOracleCircuit`,
     `LowBitOracleExprCircuit`, evaluated on EITHER raw `(x, y)` OR free right-shifted quotients
     `(q_x, q_y) = (x >> r_x, y >> r_y)`): even with **unboundedly many (`k = 10^6, 2^{100}`, ANY
     `k : ℕ`)** arbitrary Boolean cuts / parities / carries / nonlinear circuits reading the bottom
     `r_x` bits of `x` and bottom `r_y` bits of `y`, the total strip count is `≤ 2^(r_x + r_y)` —
     forcing **`2^(252 - 2(r_x + r_y)) < D`** and **`253 - 2(r_x + r_y) ≤ depth`** on `secp256k1`
     for EVERY `r_x + r_y ≤ 125` (`r = 60, k = 2^{100} → D > 2^{132}, depth ≥ 133`; `r = 125 → 5 ≤ D`),
     and **`2^(380 - 2(r_x + r_y)) < D`** for EVERY `r_x + r_y ≤ 189` across ALL FIVE 384-bit
     `secp384k1` candidates!

2. **Section 2 (Pillar 2) — Smashing Past `k = 125` to ALL 512 / 768 Bit-Extraction Cuts (`B`-Formula
   Banks & Additive / Affine Bit-Offset Hybrids):**
   * Proves `secp256k1_full_512_bit_router_universal` (and `secp384k1_full_768_bit_router_universal`):
     every function `route : ZMod p × ZMod p → Fin B` is equivalent to an arbitrary Boolean router
     reading **ALL 256 `LSB` bits of `x` AND ALL 256 `LSB` bits of `y` (`k = 512`, way past
     `k = 125`!)**.
   * Formalizes `FullBitRoutedRatCircuit p B` (`route : ZMod p × ZMod p → Fin B`,
     `branch : Fin B → RatExpr p`) and `FullBitRoutedRatBank p B`, proving that for EVERY
     `B ≤ 2^{125}` on `secp256k1`, **`2^{252} < B^2 * D`** (`B = 10^6 → D > 2^{212}, depth ≥ 213`;
     `B = 2^{60} → D > 2^{132}, depth ≥ 133`; `B = 2^{124} → 21 ≤ D`; `B = 2^{125} → 5 ≤ D`), and
     for EVERY `B ≤ 2^{189}` across all five `secp384k1` candidates, **`2^{380} < B^2 * D`**!
   * Formalizes **Additive & Affine Bit-Offset Hybrids** (`AffineBitOffsetHybrid p B₀`:
     `a(bits(x, y)) * R_i(x, y) + c(bits(x, y))`), proving zero degree inflation
     (`totalDegree_affine_comb_le`) and **`2^{252} < (B₀ * C)^2 * D`** whenever `(a, c)` takes at
     most `C` field values with `B₀ * C ≤ 2^{125}` — so a single smooth rational sheet `R(x, y)`
     plus an arbitrary 512-bit Boolean offset `c(x, y) ∈ [0, 2^{60})` STILL forces
     **`2^{132} < deg(R)`** and **`133 ≤ R.depth`**!

3. **Section 3 (Pillar 3) — Exact `k = 128` Strip-Equidistribution Wall & Cross-Strip Necessity
   (Honest Diagnosis of Missing Lemma #1):**
   * Proves `lsb_full_256_plus_ysign_deg0_upper_bound`: at `B = 2^{257}` (`256` `LSB` bits of `x` +
     `1` `y`-parity bit), **`maxDeg = 0, maxDepth = 0`** trivially solves exact `secp256k1` ECDLP!
   * Proves the **Heavy-Strip vs. Equidistribution Dichotomy** for ANY `k` (including `k = 150, 200`):
     EITHER every `mod 2^k` strip holds `≤ M_max` curve points, OR the heaviest strip alone forces
     `M_max * (M_max + 1) ≤ 2 (n - 1) (6 D + 2)`, `M_max^2 / (12 n) ≤ D`, and
     `(M_max^2 - 4 n) / (12 n) < D` (whenever `4 n ≤ M_max^2`)!
   * Proves the **Exact `k = 128` Single-Strip Wall** (`secp256k1_k128_single_strip_wall` and
     `secp384k1_k192_single_strip_wall`): for `k ≥ 128` on `secp256k1`, balanced strips
     (`M_r ≤ 2^{128} - 1`, matching `⌈(n - 1) / 2^128⌉`) have Lange–Winterhof ratio
     `M_r (M_r - 1) / (2 (n - 1)) < 1 / 2` (and `< 1` even at `M_r = 2^{128}`), so `D = 0`
     trivially satisfies the single-strip inequality on EVERY strip!
   * Proves the **Exact Cross-Strip Pair Accounting Law** (`cross_strip_pairs_accounting`,
     `secp256k1_cross_strip_necessity_above_k128`): when every strip has size `≤ 2^{128}`,
     same-strip pairs are `< 2^{-127}` of all ordered shift pairs while cross-strip pairs carry
     `≥ (n - 1)(n - 1 - 2^{128}) / 2` — mathematically proving that crossing `k = 128` with
     `B ≥ 2^{128}` formulas REQUIRES a **cross-strip algebraic correlation lemma**!

4. **Section 4 (Pillar 4) — Paul's Loophole Test & Unified Capstone (`lsb_strip_bridge_master_theorem`):**
   * Verifies that the exact same `FullBitRoutedRatCircuit` and `LowBitOracleExprCircuit` models
     cleanly collapse on:
     - **Anomalous `n = p`** (`B = 1`, `r = 0`, `maxDeg = 1`, `maxDepth = 1`, wired into
       `AlgebraicBooleanBridgeFloor.anomalous_zero_cut_degree_one_collapse`, transparently acting on
       the post-isomorphism additive coordinate `anomCurve5Iso` / `smartExtract`), AND
     - **Smooth `#E = 6`** (`WeakCurveEdge.smoothCurve5` on raw affine `(x, y)`: `y`-only `B = 5` in
       `FullBitRoutedRatCircuit`, AND `r = 3` low bits (`r_x = 2, r_y = 1`) in
       `LowBitOracleExprCircuit`, with `maxDeg = 0`, `maxDepth = 0`)!
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace RhoFloor.LSBStripAlgebraBridgeFloor

open scoped Polynomial
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.StructuredScissorBridgeFloor

/-! ## Section 1 (Pillar 1): Exact Birational Strip Isomorphism (`x = M · q + r`) & Arbitrary Low-`r`-Bit Boolean Oracles -/

section Pillar1BirationalStrip

/-! ### 1A. Euclidean Strip Coordinates, Coprimality, & Exact Degree-Preserving Birational Automorphism -/

/-- Stripped quotient coordinate `q = ⌊x.val / M⌋ mod p` for Euclidean strip slicing
`x.val = M · (x.val / M) + (x.val % M)`. -/
def stripQuot {p : ℕ} (M : ℕ) (x : ZMod p) : ZMod p :=
  ((x.val / M : ℕ) : ZMod p)

/-- Stripped remainder index `r₀ = x.val % M ∈ {0, ..., M - 1}`. -/
def stripRem {p : ℕ} (M : ℕ) (x : ZMod p) : ℕ :=
  x.val % M

@[simp] theorem stripQuot_one {p : ℕ} [NeZero p] (x : ZMod p) :
    stripQuot 1 x = x := by
  simp [stripQuot]

@[simp] theorem stripRem_one {p : ℕ} (x : ZMod p) :
    stripRem 1 x = 0 :=
  Nat.mod_one _

/-- Any modulus `M` coprime to prime `p` is nonzero in `ZMod p`. -/
theorem zmod_natCast_ne_zero_of_coprime {p M : ℕ} [hp : Fact p.Prime]
    (hcop : Nat.Coprime M p) : (M : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ M := (ZMod.natCast_eq_zero_iff M p).mp h0
  have hgcd : p ∣ Nat.gcd M p := Nat.dvd_gcd hdvd dvd_rfl
  rw [hcop.gcd_eq_one] at hgcd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hgcd
  have h2 : 2 ≤ p := hp.out.two_le
  omega

/-- Every power of `2` is coprime to every odd prime `p > 2`. -/
theorem coprime_two_pow_of_odd_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) (r : ℕ) :
    Nat.Coprime (2 ^ r) p := by
  have h2p : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact hp.out.coprime_iff_not_dvd.mpr fun hdvd => by
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  exact h2p.pow_left r

/-- Every power `2 ^ r` is invertible (nonzero) in `ZMod p` for any odd prime `p > 2`. -/
theorem zmod_two_pow_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (r : ℕ) :
    ((2 ^ r : ℕ) : ZMod p) ≠ 0 :=
  zmod_natCast_ne_zero_of_coprime (coprime_two_pow_of_odd_prime hp2 r)

/-- **Exact Affine Strip Decomposition in `ZMod p`:**
For EVERY modulus `M : ℕ` and EVERY `x : ZMod p`,
`(M : ZMod p) * stripQuot M x + (stripRem M x : ZMod p) = x`. -/
theorem strip_affine_decomp {p : ℕ} [NeZero p] (M : ℕ) (x : ZMod p) :
    (M : ZMod p) * stripQuot M x + (stripRem M x : ZMod p) = x := by
  unfold stripQuot stripRem
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- **Exact Linear Quotient Formula Inside a Strip:**
Whenever `(M : ZMod p) ≠ 0` (e.g., `Nat.Coprime M p`, or `M = 2 ^ r` on odd prime `p`), the
non-algebraic integer quotient `stripQuot M x = ⌊x.val / M⌋` equals the degree-`1` affine field
function `(M : ZMod p)⁻¹ * (x - (stripRem M x : ZMod p))`! -/
theorem stripQuot_eq_inv_mul_sub {p : ℕ} [Fact p.Prime] {M : ℕ} (hM : (M : ZMod p) ≠ 0)
    (x : ZMod p) :
    stripQuot M x = (M : ZMod p)⁻¹ * (x - (stripRem M x : ZMod p)) := by
  have hdec := strip_affine_decomp M x
  have hsub : x - (stripRem M x : ZMod p) = (M : ZMod p) * stripQuot M x := by
    linear_combination -hdec
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]

/-- Exact bridge between Wave 20's `lsbSig` / `lsbWitness` and modular strip remainders `x % 2 ^ r`:
`x % 2 ^ r = lsbWitness r (lsbSig r x)`. -/
theorem mod_two_pow_eq_lsbWitness (r x : ℕ) :
    x % 2 ^ r = lsbWitness r (lsbSig r x) := by
  induction r with
  | zero => simp [lsbWitness, Nat.mod_one]
  | succ r ih =>
    have hstep : lsbWitness (r + 1) (lsbSig (r + 1) x) =
        lsbWitness r (lsbSig r x) + if x.testBit r then 2 ^ r else 0 := by
      unfold lsbWitness lsbSig
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hstep, ← ih, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : x = 2 ^ (r + 1) * (x / 2 ^ r / 2) + (x % 2 ^ r + 2 ^ r * (x / 2 ^ r % 2)) := by
      have h1 : x = 2 ^ r * (x / 2 ^ r) + x % 2 ^ r := (Nat.div_add_mod x (2 ^ r)).symm
      have h2 : x / 2 ^ r = 2 * (x / 2 ^ r / 2) + x / 2 ^ r % 2 :=
        (Nat.div_add_mod (x / 2 ^ r) 2).symm
      have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
      rw [hpow]
      calc x = 2 ^ r * (2 * (x / 2 ^ r / 2) + x / 2 ^ r % 2) + x % 2 ^ r := by rw [← h2, ← h1]
        _ = 2 ^ r * 2 * (x / 2 ^ r / 2) + (x % 2 ^ r + 2 ^ r * (x / 2 ^ r % 2)) := by ring
    have hrem_lt : x % 2 ^ r + 2 ^ r * (x / 2 ^ r % 2) < 2 ^ (r + 1) := by
      have hlt1 : x % 2 ^ r < 2 ^ r := Nat.mod_lt x (by positivity)
      have hlt2 : x / 2 ^ r % 2 ≤ 1 := by omega
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
      have hmul : 2 ^ r * (x / 2 ^ r % 2) ≤ 2 ^ r := by
        calc 2 ^ r * (x / 2 ^ r % 2) ≤ 2 ^ r * 1 := Nat.mul_le_mul_left _ hlt2
          _ = 2 ^ r := mul_one _
      omega
    have hmod_eq : x % 2 ^ (r + 1) = x % 2 ^ r + 2 ^ r * (x / 2 ^ r % 2) := by
      conv_lhs => rw [hdiv]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    rw [hmod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ r) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Two natural numbers agree on their bottom `r` `LSB` bits (`lsbSig r`) if and only if they lie
in the same `mod 2 ^ r` pasta strip! -/
theorem lsbSig_eq_iff_mod_two_pow_eq (r x₁ x₂ : ℕ) :
    lsbSig r x₁ = lsbSig r x₂ ↔ x₁ % 2 ^ r = x₂ % 2 ^ r := by
  constructor
  · intro h
    rw [mod_two_pow_eq_lsbWitness, mod_two_pow_eq_lsbWitness, h]
  · intro h
    funext i
    have h1 := lsbWitness_testBit r (lsbSig r x₁) i
    have h2 := lsbWitness_testBit r (lsbSig r x₂) i
    rw [← mod_two_pow_eq_lsbWitness] at h1 h2
    rw [← h1, h, h2]

/-- Two-coordinate affine strip pullback algebra endomorphism on `𝔽_p[X, Y]`:
substitutes `(X, Y) ↦ (a_x · Q_x + c_x, a_y · Q_y + c_y)`. -/
noncomputable def stripPullbackXY {p : ℕ} (a_x c_x a_y c_y : ZMod p) :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.aeval
    ![MvPolynomial.C a_x * MvPolynomial.X 0 + MvPolynomial.C c_x,
      MvPolynomial.C a_y * MvPolynomial.X 1 + MvPolynomial.C c_y]

/-- Inverse two-coordinate affine strip pushforward on `𝔽_p[Q_x, Q_y] → 𝔽_p[X, Y]`:
substitutes `(Q_x, Q_y) ↦ (a_x⁻¹ · (X - c_x), a_y⁻¹ · (Y - c_y))`. -/
noncomputable def stripPushforwardXY {p : ℕ} (a_x c_x a_y c_y : ZMod p) :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  stripPullbackXY a_x⁻¹ (-(a_x⁻¹ * c_x)) a_y⁻¹ (-(a_y⁻¹ * c_y))

/-- Single-coordinate (`x = a · q + c`, `y = y`) affine strip pullback on `𝔽_p[X, Y]`. -/
noncomputable def stripPullback {p : ℕ} (a c : ZMod p) :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  stripPullbackXY a c 1 0

/-- Single-coordinate (`q = a⁻¹ · (x - c)`, `y = y`) affine strip pushforward on `𝔽_p[Q, Y]`. -/
noncomputable def stripPushforward {p : ℕ} (a c : ZMod p) :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  stripPushforwardXY a c 1 0

@[simp] theorem stripPullbackXY_C {p : ℕ} (a_x c_x a_y c_y r : ZMod p) :
    stripPullbackXY a_x c_x a_y c_y (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [stripPullbackXY]

@[simp] theorem stripPullbackXY_X0 {p : ℕ} (a_x c_x a_y c_y : ZMod p) :
    stripPullbackXY a_x c_x a_y c_y (MvPolynomial.X 0) =
      MvPolynomial.C a_x * MvPolynomial.X 0 + MvPolynomial.C c_x := by
  simp [stripPullbackXY]

@[simp] theorem stripPullbackXY_X1 {p : ℕ} (a_x c_x a_y c_y : ZMod p) :
    stripPullbackXY a_x c_x a_y c_y (MvPolynomial.X 1) =
      MvPolynomial.C a_y * MvPolynomial.X 1 + MvPolynomial.C c_y := by
  simp [stripPullbackXY]

theorem eval_stripPullbackXY {p : ℕ} (a_x c_x a_y c_y q_x q_y : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial.eval ![q_x, q_y] (stripPullbackXY a_x c_x a_y c_y P) =
      MvPolynomial.eval ![a_x * q_x + c_x, a_y * q_y + c_y] P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp
  | add P₁ P₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    fin_cases i
    · change _ * MvPolynomial.eval ![q_x, q_y] (stripPullbackXY a_x c_x a_y c_y (MvPolynomial.X 0)) =
        _ * MvPolynomial.eval ![a_x * q_x + c_x, a_y * q_y + c_y] (MvPolynomial.X 0)
      simp
    · change _ * MvPolynomial.eval ![q_x, q_y] (stripPullbackXY a_x c_x a_y c_y (MvPolynomial.X 1)) =
        _ * MvPolynomial.eval ![a_x * q_x + c_x, a_y * q_y + c_y] (MvPolynomial.X 1)
      simp

theorem eval_stripPushforwardXY {p : ℕ} (a_x c_x a_y c_y x y : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial.eval ![x, y] (stripPushforwardXY a_x c_x a_y c_y P) =
      MvPolynomial.eval ![a_x⁻¹ * (x - c_x), a_y⁻¹ * (y - c_y)] P := by
  unfold stripPushforwardXY
  rw [eval_stripPullbackXY]
  have hx : a_x⁻¹ * x + -(a_x⁻¹ * c_x) = a_x⁻¹ * (x - c_x) := by ring
  have hy : a_y⁻¹ * y + -(a_y⁻¹ * c_y) = a_y⁻¹ * (y - c_y) := by ring
  rw [hx, hy]

theorem eval_stripPullback {p : ℕ} (a c q y : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial.eval ![q, y] (stripPullback a c P) =
      MvPolynomial.eval ![a * q + c, y] P := by
  unfold stripPullback
  rw [eval_stripPullbackXY]
  simp

theorem eval_stripPushforward {p : ℕ} [Fact p.Prime] (a c x y : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial.eval ![x, y] (stripPushforward a c P) =
      MvPolynomial.eval ![a⁻¹ * (x - c), y] P := by
  unfold stripPushforward
  rw [eval_stripPushforwardXY]
  simp

theorem stripPullbackXY_stripPushforwardXY {p : ℕ} [Fact p.Prime]
    {a_x a_y : ZMod p} (c_x c_y : ZMod p) (hax : a_x ≠ 0) (hay : a_y ≠ 0)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    stripPullbackXY a_x c_x a_y c_y (stripPushforwardXY a_x c_x a_y c_y P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [stripPushforwardXY]
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, map_mul, ih]
    congr 1
    fin_cases i
    · change stripPullbackXY a_x c_x a_y c_y
          (stripPushforwardXY a_x c_x a_y c_y (MvPolynomial.X 0)) = MvPolynomial.X 0
      unfold stripPushforwardXY
      rw [stripPullbackXY_X0, map_add, map_mul, stripPullbackXY_C, stripPullbackXY_C,
        stripPullbackXY_X0]
      rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hax, map_one, one_mul,
        ← map_mul, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
    · change stripPullbackXY a_x c_x a_y c_y
          (stripPushforwardXY a_x c_x a_y c_y (MvPolynomial.X 1)) = MvPolynomial.X 1
      unfold stripPushforwardXY
      rw [stripPullbackXY_X1, map_add, map_mul, stripPullbackXY_C, stripPullbackXY_C,
        stripPullbackXY_X1]
      rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hay, map_one, one_mul,
        ← map_mul, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]

theorem stripPushforwardXY_stripPullbackXY {p : ℕ} [Fact p.Prime]
    {a_x a_y : ZMod p} (c_x c_y : ZMod p) (hax : a_x ≠ 0) (hay : a_y ≠ 0)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    stripPushforwardXY a_x c_x a_y c_y (stripPullbackXY a_x c_x a_y c_y P) = P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [stripPushforwardXY]
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, map_mul, ih]
    congr 1
    fin_cases i
    · change stripPushforwardXY a_x c_x a_y c_y
          (stripPullbackXY a_x c_x a_y c_y (MvPolynomial.X 0)) = MvPolynomial.X 0
      unfold stripPushforwardXY
      rw [stripPullbackXY_X0, map_add, map_mul, stripPullbackXY_C, stripPullbackXY_C,
        stripPullbackXY_X0]
      rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hax, map_one, one_mul,
        ← map_mul, add_assoc, ← map_add]
      have hc : a_x * -(a_x⁻¹ * c_x) + c_x = 0 := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hax, one_mul, neg_add_cancel]
      rw [hc, map_zero, add_zero]
    · change stripPushforwardXY a_x c_x a_y c_y
          (stripPullbackXY a_x c_x a_y c_y (MvPolynomial.X 1)) = MvPolynomial.X 1
      unfold stripPushforwardXY
      rw [stripPullbackXY_X1, map_add, map_mul, stripPullbackXY_C, stripPullbackXY_C,
        stripPullbackXY_X1]
      rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hay, map_one, one_mul,
        ← map_mul, add_assoc, ← map_add]
      have hc : a_y * -(a_y⁻¹ * c_y) + c_y = 0 := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hay, one_mul, neg_add_cancel]
      rw [hc, map_zero, add_zero]

/-- Exact `𝔽_p`-algebra automorphism of `𝔽_p[X, Y]` induced by the 2D affine strip coordinate
change `(X, Y) ↔ (a_x · Q_x + c_x, a_y · Q_y + c_y)`. -/
noncomputable def stripAlgEquivXY {p : ℕ} [Fact p.Prime] (a_x c_x a_y c_y : ZMod p)
    (hax : a_x ≠ 0) (hay : a_y ≠ 0) :
    MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  AlgEquiv.ofAlgHom (stripPullbackXY a_x c_x a_y c_y) (stripPushforwardXY a_x c_x a_y c_y)
    (AlgHom.ext fun P => stripPullbackXY_stripPushforwardXY c_x c_y hax hay P)
    (AlgHom.ext fun P => stripPushforwardXY_stripPullbackXY c_x c_y hax hay P)

/-- Exact `𝔽_p`-algebra automorphism of `𝔽_p[X, Y]` induced by the `x = a · q + c` strip change. -/
noncomputable def stripAlgEquiv {p : ℕ} [Fact p.Prime] (a c : ZMod p) (ha : a ≠ 0) :
    MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  stripAlgEquivXY a c 1 0 ha one_ne_zero

private theorem mvpoly_totalDegree_sum_le {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin 2) (ZMod p)) (B : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem mvpoly_totalDegree_pow_le {p : ℕ} (P : MvPolynomial (Fin 2) (ZMod p)) (k : ℕ) :
    (P ^ k).totalDegree ≤ k * P.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_right ih _)

private theorem mvpoly_totalDegree_linear_le {p : ℕ} (a c : ZMod p) (i : Fin 2) :
    (MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C c).totalDegree ≤ 1 := by
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have hX : (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
    unfold MvPolynomial.X
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact hX

/-- Affine strip pullback never increases total degree:
`(stripPullbackXY a_x c_x a_y c_y P).totalDegree ≤ P.totalDegree`. -/
theorem stripPullbackXY_totalDegree_le {p : ℕ} (a_x c_x a_y c_y : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    (stripPullbackXY a_x c_x a_y c_y P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply mvpoly_totalDegree_sum_le
  intro m hm
  have hmon : MvPolynomial.monomial m (P.coeff m) =
      MvPolynomial.C (P.coeff m) * MvPolynomial.X 0 ^ (m 0) * MvPolynomial.X 1 ^ (m 1) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  rw [hmon, map_mul, map_mul, map_pow, map_pow, stripPullbackXY_C, stripPullbackXY_X0,
    stripPullbackXY_X1]
  set L0 : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.C a_x * MvPolynomial.X 0 + MvPolynomial.C c_x
  set L1 : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.C a_y * MvPolynomial.X 1 + MvPolynomial.C c_y
  have h0 : L0.totalDegree ≤ 1 := mvpoly_totalDegree_linear_le a_x c_x 0
  have h1 : L1.totalDegree ≤ 1 := mvpoly_totalDegree_linear_le a_y c_y 1
  have hp0 : (L0 ^ (m 0)).totalDegree ≤ m 0 := by
    calc (L0 ^ (m 0)).totalDegree
        ≤ m 0 * L0.totalDegree := mvpoly_totalDegree_pow_le L0 (m 0)
      _ ≤ m 0 * 1 := Nat.mul_le_mul_left _ h0
      _ = m 0 := mul_one _
  have hp1 : (L1 ^ (m 1)).totalDegree ≤ m 1 := by
    calc (L1 ^ (m 1)).totalDegree
        ≤ m 1 * L1.totalDegree := mvpoly_totalDegree_pow_le L1 (m 1)
      _ ≤ m 1 * 1 := Nat.mul_le_mul_left _ h1
      _ = m 1 := mul_one _
  have hsum_le : m 0 + m 1 ≤ P.totalDegree := by
    have h := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  calc (MvPolynomial.C (P.coeff m) * L0 ^ (m 0) * L1 ^ (m 1)).totalDegree
      ≤ (MvPolynomial.C (P.coeff m) * L0 ^ (m 0)).totalDegree + (L1 ^ (m 1)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ ((MvPolynomial.C (P.coeff m)).totalDegree + (L0 ^ (m 0)).totalDegree) +
          (L1 ^ (m 1)).totalDegree :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
    _ ≤ (0 + m 0) + m 1 := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add (Nat.add_le_add_left hp0 0) hp1
    _ ≤ P.totalDegree := by omega

/-- **EXACT Degree Preservation (`deg_q = deg_x`) Under 2D Affine Strip Automorphism:**
For EVERY `a_x ≠ 0, a_y ≠ 0`, `c_x, c_y`, and EVERY `P ∈ 𝔽_p[X, Y]`,
`(stripPullbackXY a_x c_x a_y c_y P).totalDegree = P.totalDegree` AND
`(stripPushforwardXY a_x c_x a_y c_y P).totalDegree = P.totalDegree`! -/
theorem stripPullbackXY_totalDegree {p : ℕ} [Fact p.Prime] {a_x a_y : ZMod p}
    (c_x c_y : ZMod p) (hax : a_x ≠ 0) (hay : a_y ≠ 0)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    (stripPullbackXY a_x c_x a_y c_y P).totalDegree = P.totalDegree := by
  apply le_antisymm (stripPullbackXY_totalDegree_le a_x c_x a_y c_y P)
  calc P.totalDegree
      = (stripPushforwardXY a_x c_x a_y c_y (stripPullbackXY a_x c_x a_y c_y P)).totalDegree := by
        rw [stripPushforwardXY_stripPullbackXY c_x c_y hax hay P]
    _ ≤ (stripPullbackXY a_x c_x a_y c_y P).totalDegree :=
        stripPullbackXY_totalDegree_le _ _ _ _ _

theorem stripPushforwardXY_totalDegree {p : ℕ} [Fact p.Prime] {a_x a_y : ZMod p}
    (c_x c_y : ZMod p) (hax : a_x ≠ 0) (hay : a_y ≠ 0)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    (stripPushforwardXY a_x c_x a_y c_y P).totalDegree = P.totalDegree := by
  apply le_antisymm (stripPullbackXY_totalDegree_le _ _ _ _ P)
  calc P.totalDegree
      = (stripPullbackXY a_x c_x a_y c_y (stripPushforwardXY a_x c_x a_y c_y P)).totalDegree := by
        rw [stripPullbackXY_stripPushforwardXY c_x c_y hax hay P]
    _ ≤ (stripPushforwardXY a_x c_x a_y c_y P).totalDegree :=
        stripPullbackXY_totalDegree_le _ _ _ _ _

theorem stripPullback_totalDegree {p : ℕ} [Fact p.Prime] {a : ZMod p} (c : ZMod p) (ha : a ≠ 0)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    (stripPullback a c P).totalDegree = P.totalDegree :=
  stripPullbackXY_totalDegree c 0 ha one_ne_zero P

theorem stripPushforward_totalDegree {p : ℕ} [Fact p.Prime] {a : ZMod p} (c : ZMod p) (ha : a ≠ 0)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    (stripPushforward a c P).totalDegree = P.totalDegree :=
  stripPushforwardXY_totalDegree c 0 ha one_ne_zero P

/-- Defining affine curve polynomial `Y² - X³ - b ∈ 𝔽_p[X, Y]` of `y² = x³ + b`. -/
noncomputable def j0CurvePoly {p : ℕ} (b : ZMod p) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C b

/-- Defining affine curve polynomial `Y² - (a · Q + c)³ - b ∈ 𝔽_p[Q, Y]` of the stripped curve
`y² = (a · q + c)³ + b`. -/
noncomputable def j0StrippedCurvePoly {p : ℕ} (a c b : ZMod p) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 1 ^ 2 - (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C c) ^ 3 -
    MvPolynomial.C b

/-- **Exact Birational Strip Isomorphism (`strip_curve_birational_equiv`):**
For ANY prime `p`, ANY modulus `M : ℕ` coprime to `p` (in particular `M = 2 ^ r` for every `r`
on any odd prime `p > 2`!), ANY strip residue `r₀ : ℕ`, and ANY curve constant `b : ZMod p`:
1. The polynomial-ring automorphism `stripAlgEquiv (M : ZMod p) (r₀ : ZMod p)` maps the defining
   ideal generator `Y² - X³ - b` **identically** to `Y² - (M · Q + r₀)³ - b` (and inversely back);
2. It preserves total degree **EXACTLY** (`deg_q = deg_x`) for EVERY bivariate polynomial `P`;
3. The affine point map `(q, y) ↦ (M · q + r₀, y)` and its inverse `(x, y) ↦ (M⁻¹(x - r₀), y)`
   induce an exact bijection between `y² = (M · q + r₀)³ + b` and `y² = x³ + b`! -/
theorem strip_curve_birational_equiv {p M : ℕ} [Fact p.Prime] (hcop : Nat.Coprime M p)
    (r₀ : ℕ) (b : ZMod p) :
    let a : ZMod p := (M : ZMod p)
    let c : ZMod p := (r₀ : ZMod p)
    stripPullback a c (j0CurvePoly b) = j0StrippedCurvePoly a c b ∧
    stripPushforward a c (j0StrippedCurvePoly a c b) = j0CurvePoly b ∧
    (∀ P : MvPolynomial (Fin 2) (ZMod p),
      (stripPullback a c P).totalDegree = P.totalDegree ∧
      (stripPushforward a c P).totalDegree = P.totalDegree) ∧
    (∀ q y : ZMod p, (y ^ 2 = (a * q + c) ^ 3 + b ↔
      let x := a * q + c; y ^ 2 = x ^ 3 + b) ∧ a⁻¹ * ((a * q + c) - c) = q) ∧
    (∀ x y : ZMod p, a * (a⁻¹ * (x - c)) + c = x ∧
      (y ^ 2 = x ^ 3 + b ↔ y ^ 2 = (a * (a⁻¹ * (x - c)) + c) ^ 3 + b)) := by
  have ha : (M : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_coprime hcop
  have hpull : stripPullback (M : ZMod p) (r₀ : ZMod p) (j0CurvePoly b) =
      j0StrippedCurvePoly (M : ZMod p) (r₀ : ZMod p) b := by
    unfold j0CurvePoly j0StrippedCurvePoly stripPullback stripPullbackXY
    simp [map_sub, map_pow]
  refine ⟨hpull, ?_, fun P => ⟨stripPullback_totalDegree _ ha P, stripPushforward_totalDegree _ ha P⟩,
    fun q y => ⟨Iff.rfl, ?_⟩, fun x y => ?_⟩
  · rw [← hpull]
    exact stripPushforwardXY_stripPullbackXY _ 0 ha one_ne_zero _
  · rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · have hback : (M : ZMod p) * ((M : ZMod p)⁻¹ * (x - (r₀ : ZMod p))) + (r₀ : ZMod p) = x := by
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
    exact ⟨hback, by rw [hback]⟩

/-! ### 1B. Single-Strip Sharp Lange–Winterhof Bound in the Stripped Quotient Coordinate `(q, y)` -/

/-- The `mod M` pasta strip `S_{M, r₀} = {m ∈ [1, n - 1] | (x(mG)).val % M = r₀}`. -/
noncomputable def j0ModStrip {p : ℕ} [Fact p.Prime] {b : ZMod p} (G : (j0AffCurve p b).Point)
    (n M r₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun m => (j0PtX G m).val % M = r₀

/-- The `r`-bit `LSB` pasta strip `S_{r, r₀} = {m ∈ [1, n - 1] | (x(mG)).val % 2^r = r₀}`. -/
noncomputable def j0LSBStrip {p : ℕ} [Fact p.Prime] {b : ZMod p} (G : (j0AffCurve p b).Point)
    (n r r₀ : ℕ) : Finset ℕ :=
  j0ModStrip G n (2 ^ r) r₀

/-- Rational matching predicate directly in the stripped quotient coordinates
`(stripQuot M_x x, stripQuot M_y y)` (`(x >> r_x, y >> r_y)` when `M_x = 2^r_x, M_y = 2^r_y`). -/
def J0StripRatMatchesAt {p : ℕ} [Fact p.Prime] {b : ZMod p} (G : (j0AffCurve p b).Point)
    (M_x M_y : ℕ) (P Q : MvPolynomial (Fin 2) (ZMod p)) (m : ℕ) : Prop :=
  MvPolynomial.eval ![stripQuot M_x (j0PtX G m), stripQuot M_y (j0PtY G m)] Q ≠ 0 ∧
  MvPolynomial.eval ![stripQuot M_x (j0PtX G m), stripQuot M_y (j0PtY G m)] P /
    MvPolynomial.eval ![stripQuot M_x (j0PtX G m), stripQuot M_y (j0PtY G m)] Q = (m : ZMod p)

/-- **Master Single-Strip Sharp Lange–Winterhof Theorem in Stripped `(q_x, q_y)` Coordinates:**
For ANY prime-order `j = 0` curve (`n ≠ p`, `n < 2p`), ANY moduli `M_x, M_y` coprime to `p`,
ANY single strip `S ⊆ {m ∈ [1, n - 1] | x(mG).val % M_x = r₀ ∧ y(mG).val % M_y = s₀}`, and ANY
rational function `(P_q, Q_q)` in the stripped quotient coordinates `(q_x, q_y)` matching discrete
log on `S`:
1. Always (`n < 2p`): `S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * max deg(P_q) deg(Q_q) + 2)`;
2. When `n < p`: `S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * max deg(P_q) deg(Q_q) + 2)`! -/
theorem j0_single_strip_xy_rat_bound_sharp {p n M_x M_y : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (hcopX : Nat.Coprime M_x p) (hcopY : Nat.Coprime M_y p)
    (r₀ s₀ : ℕ)
    (P_q Q_q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_remX : ∀ m ∈ S, (j0PtX G m).val % M_x = r₀)
    (hS_remY : ∀ m ∈ S, (j0PtY G m).val % M_y = s₀)
    (hS_match : ∀ m ∈ S, J0StripRatMatchesAt G M_x M_y P_q Q_q m) :
    S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * max P_q.totalDegree Q_q.totalDegree + 2) ∧
    (n < p → S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * max P_q.totalDegree Q_q.totalDegree + 2)) := by
  have hMx : (M_x : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_coprime hcopX
  have hMy : (M_y : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_coprime hcopY
  set P_x := stripPushforwardXY (M_x : ZMod p) (r₀ : ZMod p) (M_y : ZMod p) (s₀ : ZMod p) P_q
  set Q_x := stripPushforwardXY (M_x : ZMod p) (r₀ : ZMod p) (M_y : ZMod p) (s₀ : ZMod p) Q_q
  have hdegP : P_x.totalDegree = P_q.totalDegree :=
    stripPushforwardXY_totalDegree _ _ hMx hMy P_q
  have hdegQ : Q_x.totalDegree = Q_q.totalDegree :=
    stripPushforwardXY_totalDegree _ _ hMx hMy Q_q
  have hmatchX : ∀ m ∈ S, J0RatMatchesAt G P_x Q_x m := by
    intro m hm
    have hqx : stripQuot M_x (j0PtX G m) = (M_x : ZMod p)⁻¹ * (j0PtX G m - (r₀ : ZMod p)) := by
      rw [stripQuot_eq_inv_mul_sub hMx, stripRem, hS_remX m hm]
    have hqy : stripQuot M_y (j0PtY G m) = (M_y : ZMod p)⁻¹ * (j0PtY G m - (s₀ : ZMod p)) := by
      rw [stripQuot_eq_inv_mul_sub hMy, stripRem, hS_remY m hm]
    have hEvP : MvPolynomial.eval ![j0PtX G m, j0PtY G m] P_x =
        MvPolynomial.eval ![stripQuot M_x (j0PtX G m), stripQuot M_y (j0PtY G m)] P_q := by
      dsimp only [P_x]
      rw [eval_stripPushforwardXY, hqx, hqy]
    have hEvQ : MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q_x =
        MvPolynomial.eval ![stripQuot M_x (j0PtX G m), stripQuot M_y (j0PtY G m)] Q_q := by
      dsimp only [Q_x]
      rw [eval_stripPushforwardXY, hqx, hqy]
    unfold J0RatMatchesAt
    rw [hEvP, hEvQ]
    exact hS_match m hm
  have hlw := j0_lange_winterhof_rat_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    P_x Q_x S hS_sub hmatchX
  rwa [hdegP, hdegQ] at hlw

/-- **Single `LSB` Pasta Strip Sharp Bound (`j0_single_lsb_strip_rat_bound_sharp`):**
For ANY `r : ℕ`, ANY residue `r₀ : ℕ`, ANY subset `S ⊆ j0LSBStrip G n r r₀`, and ANY rational
function `(P_q, Q_q)` in the stripped quotient coordinate `(q, y)` (`q = x.val / 2^r mod p`)
matching discrete log on `S`:
1. `S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * max P_q.totalDegree Q_q.totalDegree + 2)`;
2. `n < p → S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * max P_q.totalDegree Q_q.totalDegree + 2)`! -/
theorem j0_single_lsb_strip_rat_bound_sharp {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (r r₀ : ℕ)
    (P_q Q_q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ j0LSBStrip G n r r₀)
    (hS_match : ∀ m ∈ S,
      MvPolynomial.eval ![stripQuot (2 ^ r) (j0PtX G m), j0PtY G m] Q_q ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ r) (j0PtX G m), j0PtY G m] P_q /
        MvPolynomial.eval ![stripQuot (2 ^ r) (j0PtX G m), j0PtY G m] Q_q = (m : ZMod p)) :
    S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * max P_q.totalDegree Q_q.totalDegree + 2) ∧
    (n < p → S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * max P_q.totalDegree Q_q.totalDegree + 2)) := by
  have hS_icc : S ⊆ Finset.Icc 1 (n - 1) :=
    Finset.Subset.trans hS_sub (Finset.filter_subset _ _)
  have hS_rem : ∀ m ∈ S, (j0PtX G m).val % 2 ^ r = r₀ :=
    fun m hm => (Finset.mem_filter.mp (hS_sub hm)).2
  exact j0_single_strip_xy_rat_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    (coprime_two_pow_of_odd_prime (by omega) r) (Nat.coprime_one_left p) r₀ 0
    P_q Q_q S hS_icc hS_rem (fun m _ => Nat.mod_one _)
    (fun m hm => by
      unfold J0StripRatMatchesAt
      simpa only [stripQuot_one] using hS_match m hm)

/-- Bitcoin `secp256k1` single `LSB` strip bound in the stripped quotient coordinate
`(stripQuot (2 ^ r) (ptX m), ptY m)`. -/
theorem secp256k1_single_lsb_strip_rat_bound_sharp (r r₀ : ℕ)
    (P_q Q_q : MvPolynomial (Fin 2) (ZMod Secp256k1.p))
    (S : Finset ℕ)
    (hS_sub : S ⊆ (Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
      (AlgebraicFloor.ptX m).val % 2 ^ r = r₀)
    (hS_match : ∀ m ∈ S,
      MvPolynomial.eval ![stripQuot (2 ^ r) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] Q_q ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ r) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] P_q /
        MvPolynomial.eval ![stripQuot (2 ^ r) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] Q_q =
        (m : ZMod Secp256k1.p)) :
    S.card * (S.card - 1) ≤
      2 * (Secp256k1.n - 1) * (6 * max P_q.totalDegree Q_q.totalDegree + 2) := by
  have hsub' : S ⊆ j0LSBStrip (b := (7 : ZMod Secp256k1.p)) Secp256k1.G Secp256k1.n r r₀ := by
    intro m hm
    have hmem := Finset.mem_filter.mp (hS_sub hm)
    have hi := Finset.mem_Icc.mp hmem.1
    rcases secp256k1_j0Pt_eq_pt hi.1 (by omega) with ⟨hx, _⟩
    exact Finset.mem_filter.mpr ⟨hmem.1, by rw [hx]; exact hmem.2⟩
  have hmatch' : ∀ m ∈ S,
      MvPolynomial.eval ![stripQuot (2 ^ r) (j0PtX (b := 7) Secp256k1.G m),
        j0PtY (b := 7) Secp256k1.G m] Q_q ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ r) (j0PtX (b := 7) Secp256k1.G m),
        j0PtY (b := 7) Secp256k1.G m] P_q /
      MvPolynomial.eval ![stripQuot (2 ^ r) (j0PtX (b := 7) Secp256k1.G m),
        j0PtY (b := 7) Secp256k1.G m] Q_q = (m : ZMod Secp256k1.p) := by
    intro m hm
    have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_sub hm)).1
    rcases secp256k1_j0Pt_eq_pt hi.1 (by omega) with ⟨hx, hy⟩
    rw [hx, hy]
    exact hS_match m hm
  exact (j0_single_lsb_strip_rat_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) r r₀ P_q Q_q S hsub' hmatch').2
    (by decide)

/-! ### 1C. Low-`r`-Bit Arbitrary-Boolean-Oracle Theorem (`k` Completely Unbounded!) -/

/-- **Low-`(r_x, r_y)`-Bit Arbitrary-Boolean-Oracle Circuit (`LowBitOracleCircuit p r_x r_y k`):**
Permits **ARBITRARILY MANY (`k` completely unbounded — `10^6`, `2^{100}`, ANY `k : ℕ`)** Boolean
cuts / parities / carries / nonlinear circuits reading the ENTIRE bottom `r_x` bits of `x`
(`lsbSig r_x x.val`) and bottom `r_y` bits of `y` (`lsbSig r_y y.val`), selecting a bivariate
rational function `(num sig, den sig)` evaluated on EITHER raw `(x, y)` (`evalOpt`) OR the free
right-shifted stripped quotients `(stripQuot (2^r_x) x, stripQuot (2^r_y) y)` (`evalStripOpt`)! -/
structure LowBitOracleCircuit (p r_x r_y k : ℕ) where
  cuts : Fin k → ((Fin r_x → Bool) × (Fin r_y → Bool) → Bool)
  num : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)
  den : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)

namespace LowBitOracleCircuit

def signature {p r_x r_y k : ℕ} (H : LowBitOracleCircuit p r_x r_y k) (x y : ZMod p) :
    Fin k → Bool :=
  fun i => H.cuts i (lsbSig r_x x.val, lsbSig r_y y.val)

noncomputable def maxDeg {p r_x r_y k : ℕ} (H : LowBitOracleCircuit p r_x r_y k) : ℕ :=
  Finset.univ.sup fun s : Fin k → Bool => max (H.num s).totalDegree (H.den s).totalDegree

theorem branch_maxDeg_le {p r_x r_y k : ℕ} (H : LowBitOracleCircuit p r_x r_y k)
    (s : Fin k → Bool) :
    max (H.num s).totalDegree (H.den s).totalDegree ≤ H.maxDeg :=
  Finset.le_sup (f := fun s : Fin k → Bool => max (H.num s).totalDegree (H.den s).totalDegree)
    (Finset.mem_univ s)

/-- Evaluation of `LowBitOracleCircuit` on raw affine `(x, y)`. -/
noncomputable def evalOpt {p r_x r_y k : ℕ} [Fact p.Prime]
    (H : LowBitOracleCircuit p r_x r_y k) (x y : ZMod p) : Option (ZMod p) :=
  let s := H.signature x y
  let q := MvPolynomial.eval ![x, y] (H.den s)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (H.num s) / q)

/-- Evaluation of `LowBitOracleCircuit` directly on the right-shifted stripped quotients
`(stripQuot (2 ^ r_x) x, stripQuot (2 ^ r_y) y)`! -/
noncomputable def evalStripOpt {p r_x r_y k : ℕ} [Fact p.Prime]
    (H : LowBitOracleCircuit p r_x r_y k) (x y : ZMod p) : Option (ZMod p) :=
  let s := H.signature x y
  let qx := stripQuot (2 ^ r_x) x
  let qy := stripQuot (2 ^ r_y) y
  let q := MvPolynomial.eval ![qx, qy] (H.den s)
  if q = 0 then none else some (MvPolynomial.eval ![qx, qy] (H.num s) / q)

theorem evalOpt_eq_some_iff {p r_x r_y k : ℕ} [Fact p.Prime]
    (H : LowBitOracleCircuit p r_x r_y k) (x y val : ZMod p) :
    H.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (H.den (H.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (H.num (H.signature x y)) /
        MvPolynomial.eval ![x, y] (H.den (H.signature x y)) = val := by
  unfold evalOpt; dsimp only; split_ifs with hq <;> simp [hq]

theorem evalStripOpt_eq_some_iff {p r_x r_y k : ℕ} [Fact p.Prime]
    (H : LowBitOracleCircuit p r_x r_y k) (x y val : ZMod p) :
    H.evalStripOpt x y = some val ↔
      MvPolynomial.eval ![stripQuot (2 ^ r_x) x, stripQuot (2 ^ r_y) y] (H.den (H.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ r_x) x, stripQuot (2 ^ r_y) y] (H.num (H.signature x y)) /
        MvPolynomial.eval ![stripQuot (2 ^ r_x) x, stripQuot (2 ^ r_y) y] (H.den (H.signature x y)) =
        val := by
  unfold evalStripOpt; dsimp only; split_ifs with hq <;> simp [hq]

end LowBitOracleCircuit

/-- Expression-depth-tracked version of `LowBitOracleCircuit`, with explicit `RatExpr p` leaves
supporting both raw `(x, y)` (`evalOpt`) and stripped quotient `(x >> r_x, y >> r_y)` (`evalStripOpt`)
evaluation! -/
structure LowBitOracleExprCircuit (p r_x r_y k : ℕ) where
  cuts : Fin k → ((Fin r_x → Bool) × (Fin r_y → Bool) → Bool)
  branch : (Fin k → Bool) → RatExpr p

namespace LowBitOracleExprCircuit

def signature {p r_x r_y k : ℕ} (E : LowBitOracleExprCircuit p r_x r_y k) (x y : ZMod p) :
    Fin k → Bool :=
  fun i => E.cuts i (lsbSig r_x x.val, lsbSig r_y y.val)

noncomputable def maxDepth {p r_x r_y k : ℕ} (E : LowBitOracleExprCircuit p r_x r_y k) : ℕ :=
  Finset.univ.sup fun s : Fin k → Bool => (E.branch s).depth

noncomputable def toPolyCircuit {p r_x r_y k : ℕ} (E : LowBitOracleExprCircuit p r_x r_y k) :
    LowBitOracleCircuit p r_x r_y k where
  cuts := E.cuts
  num := fun s => (E.branch s).toRat.1
  den := fun s => (E.branch s).toRat.2

theorem toPolyCircuit_maxDeg_le {p r_x r_y k : ℕ} (E : LowBitOracleExprCircuit p r_x r_y k) :
    E.toPolyCircuit.maxDeg ≤ 2 ^ E.maxDepth := by
  unfold LowBitOracleCircuit.maxDeg toPolyCircuit maxDepth
  rw [Finset.sup_le_iff]
  intro s _
  exact le_trans (E.branch s).maxDegree_le_two_pow_depth
    (Nat.pow_le_pow_right (by decide)
      (Finset.le_sup (f := fun b : Fin k → Bool => (E.branch b).depth) (Finset.mem_univ s)))

def evalOpt {p r_x r_y k : ℕ} [Fact p.Prime]
    (E : LowBitOracleExprCircuit p r_x r_y k) (x y : ZMod p) : Option (ZMod p) :=
  (E.branch (E.signature x y)).evalOpt x y

def evalStripOpt {p r_x r_y k : ℕ} [Fact p.Prime]
    (E : LowBitOracleExprCircuit p r_x r_y k) (x y : ZMod p) : Option (ZMod p) :=
  (E.branch (E.signature x y)).evalOpt (stripQuot (2 ^ r_x) x) (stripQuot (2 ^ r_y) y)

theorem evalOpt_eq_some_toPoly {p r_x r_y k : ℕ} [Fact p.Prime]
    (E : LowBitOracleExprCircuit p r_x r_y k) {x y val : ZMod p}
    (h : E.evalOpt x y = some val) :
    E.toPolyCircuit.evalOpt x y = some val := by
  rw [LowBitOracleCircuit.evalOpt_eq_some_iff]
  exact RatExpr.evalOpt_eq_div (E.branch (E.signature x y)) x y val h

theorem evalStripOpt_eq_some_toPoly {p r_x r_y k : ℕ} [Fact p.Prime]
    (E : LowBitOracleExprCircuit p r_x r_y k) {x y val : ZMod p}
    (h : E.evalStripOpt x y = some val) :
    E.toPolyCircuit.evalStripOpt x y = some val := by
  rw [LowBitOracleCircuit.evalStripOpt_eq_some_iff]
  exact RatExpr.evalOpt_eq_div (E.branch (E.signature x y))
    (stripQuot (2 ^ r_x) x) (stripQuot (2 ^ r_y) y) val h

end LowBitOracleExprCircuit

/-- **Low-Bit Strip Cardinality Bound (Independent of `k`!):**
The combined low-bit vector `(lsbSig r_x x.val, lsbSig r_y y.val)` takes at most
**`2 ^ (r_x + r_y)`** values over ANY finite domain `Ω` — completely independent of how many
Boolean cuts `k` are computed from those bits! -/
theorem lowBit_strip_image_card_le {p r_x r_y : ℕ} {α : Type*} [DecidableEq α]
    (Ω : Finset α) (xy : α → ZMod p × ZMod p) :
    (Ω.image fun a => (lsbSig r_x (xy a).1.val, lsbSig r_y (xy a).2.val)).card ≤
      2 ^ (r_x + r_y) := by
  calc (Ω.image fun a => (lsbSig r_x (xy a).1.val, lsbSig r_y (xy a).2.val)).card
      ≤ (Finset.univ : Finset ((Fin r_x → Bool) × (Fin r_y → Bool))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ r_x * 2 ^ r_y := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    _ = 2 ^ (r_x + r_y) := (pow_add 2 r_x r_y).symm

/-- **Master Low-`r`-Bit Arbitrary-Boolean-Oracle Theorem (Stripped Quotient Evaluation `evalStripOpt`,
`k` Completely Unbounded!):**
Even if an attacker applies **ARBITRARILY MANY (`k : ℕ` — `10^6`, `2^{100}`, ANY `k`!)** Boolean
cuts / parities / carries / nonlinear circuits to the bottom `r_x` bits of `x` and bottom `r_y`
bits of `y`, AND evaluates rational functions directly on the right-shifted stripped quotients
`(x >> r_x, y >> r_y)`:
1. Always (`n < 2p`): `n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (r_x + r_y)`;
2. When `n < p`: `n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 2 ^ (r_x + r_y)`! -/
theorem j0_lowBitOracle_strip_bound_sharp {p n r_x r_y k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : LowBitOracleCircuit p r_x r_y k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalStripOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (r_x + r_y) ∧
    (n < p → n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 2 ^ (r_x + r_y)) := by
  let Ω := Finset.Icc 1 (n - 1)
  let stripKey : ℕ → (Fin r_x → Bool) × (Fin r_y → Bool) :=
    fun m => (lsbSig r_x (j0PtX G m).val, lsbSig r_y (j0PtY G m).val)
  have hΩ_ne : Ω.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hΩ_card : Ω.card = n - 1 := by rw [Nat.card_Icc]; simp
  have hR : (Ω.image stripKey).card ≤ 2 ^ (r_x + r_y) :=
    lowBit_strip_image_card_le Ω (fun m => (j0PtX G m, j0PtY G m))
  obtain ⟨bits, _, hS_card⟩ := exists_large_region_piece Ω stripKey (2 ^ (r_x + r_y)) hR hΩ_ne
  rw [hΩ_card] at hS_card
  set S : Finset ℕ := Ω.filter fun m => stripKey m = bits
  let sigStar : Fin k → Bool := fun i => H.cuts i bits
  have hS_sub : S ⊆ Finset.Icc 1 (n - 1) := Finset.filter_subset _ _
  have hS_remX : ∀ m ∈ S, (j0PtX G m).val % 2 ^ r_x = lsbWitness r_x bits.1 := by
    intro m hm
    have heq : lsbSig r_x (j0PtX G m).val = bits.1 := congrArg Prod.fst (Finset.mem_filter.mp hm).2
    rw [mod_two_pow_eq_lsbWitness, heq]
  have hS_remY : ∀ m ∈ S, (j0PtY G m).val % 2 ^ r_y = lsbWitness r_y bits.2 := by
    intro m hm
    have heq : lsbSig r_y (j0PtY G m).val = bits.2 := congrArg Prod.snd (Finset.mem_filter.mp hm).2
    rw [mod_two_pow_eq_lsbWitness, heq]
  have hS_match : ∀ m ∈ S,
      J0StripRatMatchesAt G (2 ^ r_x) (2 ^ r_y) (H.num sigStar) (H.den sigStar) m := by
    intro m hm
    have hm_f := Finset.mem_filter.mp hm
    have hm_i := Finset.mem_Icc.mp hm_f.1
    have hsig_eq : H.signature (j0PtX G m) (j0PtY G m) = sigStar := by
      funext i
      change H.cuts i (stripKey m) = H.cuts i bits
      rw [hm_f.2]
    have hev := (H.evalStripOpt_eq_some_iff _ _ _).mp (hH m hm_i.1 (by omega))
    rw [hsig_eq] at hev
    exact hev
  have hlw := j0_single_strip_xy_rat_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    (coprime_two_pow_of_odd_prime (by omega) r_x) (coprime_two_pow_of_odd_prime (by omega) r_y)
    (lsbWitness r_x bits.1) (lsbWitness r_y bits.2)
    (H.num sigStar) (H.den sigStar) S hS_sub hS_remX hS_remY hS_match
  have hdeg_le := H.branch_maxDeg_le sigStar
  set R := 2 ^ (r_x + r_y)
  have hR2 : 2 * R ^ 2 = 2 ^ (2 * (r_x + r_y) + 1) := by
    dsimp only [R]
    rw [← pow_mul, mul_comm (r_x + r_y) 2, pow_succ']
  have hnm1_pos : 0 < n - 1 := by omega
  constructor
  · by_cases hsmall : n - 1 ≤ 3 * R
    · omega
    · have hlw1 : S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * H.maxDeg + 2) :=
        le_trans hlw.1 (Nat.mul_le_mul_left _ (by omega))
      have hsub : (n - 1) - 3 * R ≤ R * (S.card - 3) := by
        rw [Nat.mul_sub_left_distrib, mul_comm R 3]; omega
      have hmul : (n - 1) * ((n - 1) - 3 * R) ≤ (n - 1) * (2 * R ^ 2 * (6 * H.maxDeg + 2)) := by
        calc (n - 1) * ((n - 1) - 3 * R)
            ≤ (R * S.card) * (R * (S.card - 3)) := Nat.mul_le_mul hS_card hsub
          _ = R ^ 2 * (S.card * (S.card - 3)) := by ring
          _ ≤ R ^ 2 * (2 * (n - 1) * (6 * H.maxDeg + 2)) := Nat.mul_le_mul_left _ hlw1
          _ = (n - 1) * (2 * R ^ 2 * (6 * H.maxDeg + 2)) := by ring
      have hc := Nat.le_of_mul_le_mul_left hmul hnm1_pos
      rw [hR2] at hc
      omega
  · intro hn_lt_p
    by_cases hsmall : n - 1 ≤ R
    · omega
    · have hlw2 : S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * H.maxDeg + 2) :=
        le_trans (hlw.2 hn_lt_p) (Nat.mul_le_mul_left _ (by omega))
      have hsub : (n - 1) - R ≤ R * (S.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; omega
      have hmul : (n - 1) * ((n - 1) - R) ≤ (n - 1) * (2 * R ^ 2 * (6 * H.maxDeg + 2)) := by
        calc (n - 1) * ((n - 1) - R)
            ≤ (R * S.card) * (R * (S.card - 1)) := Nat.mul_le_mul hS_card hsub
          _ = R ^ 2 * (S.card * (S.card - 1)) := by ring
          _ ≤ R ^ 2 * (2 * (n - 1) * (6 * H.maxDeg + 2)) := Nat.mul_le_mul_left _ hlw2
          _ = (n - 1) * (2 * R ^ 2 * (6 * H.maxDeg + 2)) := by ring
      have hc := Nat.le_of_mul_le_mul_left hmul hnm1_pos
      rw [hR2] at hc
      omega

/-- Identical bound for `LowBitOracleCircuit` evaluated on raw affine `(x, y)` (`evalOpt`). -/
theorem j0_lowBitOracle_raw_bound_sharp {p n r_x r_y k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : LowBitOracleCircuit p r_x r_y k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (r_x + r_y) ∧
    (n < p → n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 2 ^ (r_x + r_y)) := by
  let stripKey : ℕ → (Fin r_x → Bool) × (Fin r_y → Bool) :=
    fun m => (lsbSig r_x (j0PtX G m).val, lsbSig r_y (j0PtY G m).val)
  have hR : ((Finset.Icc 1 (n - 1)).image stripKey).card ≤ 2 ^ (r_x + r_y) :=
    lowBit_strip_image_card_le (Finset.Icc 1 (n - 1)) (fun m => (j0PtX G m, j0PtY G m))
  have hreg := j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    stripKey (2 ^ (r_x + r_y)) H.maxDeg hR
    (fun bits => H.num (fun i => H.cuts i bits))
    (fun bits => H.den (fun i => H.cuts i bits))
    (fun bits _ => H.branch_maxDeg_le (fun i => H.cuts i bits))
    (fun m hm1 hmn => (H.evalOpt_eq_some_iff _ _ _).mp (hH m hm1 hmn))
  have hR2 : 2 * (2 ^ (r_x + r_y)) ^ 2 = 2 ^ (2 * (r_x + r_y) + 1) := by
    rw [← pow_mul, mul_comm (r_x + r_y) 2, pow_succ']
  rw [hR2] at hreg
  exact hreg

/-- **Bitcoin `secp256k1` Low-`r`-Bit Arbitrary-Boolean-Oracle Floor (`∀ r_x + r_y ≤ 125`, `∀ k : ℕ`):**
Even with **ARBITRARILY MANY (`k` completely unbounded — `10^6`, `2^{100}`, ANY `k`!)** Boolean
cuts reading the bottom `r_x` bits of `x` and bottom `r_y` bits of `y` (`r_x + r_y ≤ 125`),
AND even evaluating directly on the right-shifted stripped quotients `(x >> r_x, y >> r_y)`:
1. **`2 ^ (252 - 2 * (r_x + r_y)) < H.maxDeg`**;
2. **`253 - 2 * (r_x + r_y) ≤ E.maxDepth`**! -/
theorem secp256k1_lowBitOracle_strip_deg_floor {r_x r_y k : ℕ} (hr : r_x + r_y ≤ 125)
    (H : LowBitOracleCircuit Secp256k1.p r_x r_y k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 2 ^ (r_x + r_y) ∧
    2 ^ (252 - 2 * (r_x + r_y)) < H.maxDeg := by
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalStripOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_lowBitOracle_strip_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) H hH').2 (by decide)
  refine ⟨hb, ?_⟩
  have hR_le : 2 ^ (r_x + r_y) ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hr
  have hR2 : 2 * (2 ^ (r_x + r_y)) ^ 2 = 2 ^ (2 * (r_x + r_y) + 1) := by
    rw [← pow_mul, mul_comm (r_x + r_y) 2, pow_succ']
  have hb' : Secp256k1.n - 1 ≤ 2 * (2 ^ (r_x + r_y)) ^ 2 * (6 * H.maxDeg + 2) + 2 ^ (r_x + r_y) := by
    rwa [hR2]
  have hprod := secp256k1_deg_floor_of_full_region_bound hR_le hb'
  by_contra hle; push Not at hle
  have hmul : (2 ^ (r_x + r_y)) ^ 2 * H.maxDeg ≤ 2 ^ 252 := by
    calc (2 ^ (r_x + r_y)) ^ 2 * H.maxDeg
        ≤ (2 ^ (r_x + r_y)) ^ 2 * 2 ^ (252 - 2 * (r_x + r_y)) := Nat.mul_le_mul_left _ hle
      _ = 2 ^ (2 * (r_x + r_y)) * 2 ^ (252 - 2 * (r_x + r_y)) := by
          rw [← pow_mul, mul_comm (r_x + r_y) 2]
      _ = 2 ^ (2 * (r_x + r_y) + (252 - 2 * (r_x + r_y))) := (pow_add 2 _ _).symm
      _ = 2 ^ 252 := by congr 1; omega
  omega

/-- Identical `secp256k1` floor for `LowBitOracleCircuit` evaluated on raw `(x, y)`. -/
theorem secp256k1_lowBitOracle_raw_deg_floor {r_x r_y k : ℕ} (hr : r_x + r_y ≤ 125)
    (H : LowBitOracleCircuit Secp256k1.p r_x r_y k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 2 ^ (r_x + r_y) ∧
    2 ^ (252 - 2 * (r_x + r_y)) < H.maxDeg := by
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_lowBitOracle_raw_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) H hH').2 (by decide)
  refine ⟨hb, ?_⟩
  have hR_le : 2 ^ (r_x + r_y) ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hr
  have hR2 : 2 * (2 ^ (r_x + r_y)) ^ 2 = 2 ^ (2 * (r_x + r_y) + 1) := by
    rw [← pow_mul, mul_comm (r_x + r_y) 2, pow_succ']
  have hb' : Secp256k1.n - 1 ≤ 2 * (2 ^ (r_x + r_y)) ^ 2 * (6 * H.maxDeg + 2) + 2 ^ (r_x + r_y) := by
    rwa [hR2]
  have hprod := secp256k1_deg_floor_of_full_region_bound hR_le hb'
  by_contra hle; push Not at hle
  have hmul : (2 ^ (r_x + r_y)) ^ 2 * H.maxDeg ≤ 2 ^ 252 := by
    calc (2 ^ (r_x + r_y)) ^ 2 * H.maxDeg
        ≤ (2 ^ (r_x + r_y)) ^ 2 * 2 ^ (252 - 2 * (r_x + r_y)) := Nat.mul_le_mul_left _ hle
      _ = 2 ^ (2 * (r_x + r_y)) * 2 ^ (252 - 2 * (r_x + r_y)) := by
          rw [← pow_mul, mul_comm (r_x + r_y) 2]
      _ = 2 ^ (2 * (r_x + r_y) + (252 - 2 * (r_x + r_y))) := (pow_add 2 _ _).symm
      _ = 2 ^ 252 := by congr 1; omega
  omega

/-- Exact arithmetic-depth floor for `LowBitOracleExprCircuit` on `secp256k1` (stripped quotient
evaluation): **`253 - 2 * (r_x + r_y) ≤ E.maxDepth`** for EVERY `r_x + r_y ≤ 125` and ANY `k`! -/
theorem secp256k1_lowBitOracle_strip_depth_floor {r_x r_y k : ℕ} (hr : r_x + r_y ≤ 125)
    (E : LowBitOracleExprCircuit Secp256k1.p r_x r_y k)
    (hE : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      E.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    253 - 2 * (r_x + r_y) ≤ E.maxDepth := by
  have hdeg := (secp256k1_lowBitOracle_strip_deg_floor hr E.toPolyCircuit
    (fun m hm1 hmn => E.evalStripOpt_eq_some_toPoly (hE m hm1 hmn))).2
  have hle := E.toPolyCircuit_maxDeg_le
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ E.maxDepth ≤ 2 ^ (252 - 2 * (r_x + r_y)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Concrete `secp256k1` Low-`r`-Bit Arbitrary-Boolean-Oracle Milestones:
* `r = 60` low bits of `x`, **`k = 2 ^ 100`** arbitrary Boolean cuts → **`2 ^ 132 < D`** and
  **`133 ≤ depth`**!
* `r_x = 60, r_y = 60` (`120` low bits across `x, y`), **`k = 2 ^ 100`** arbitrary Boolean cuts →
  **`2 ^ 12 < D`** and **`13 ≤ depth`**!
* `r = 124` low bits of `x`, **ANY `k`** → **`21 ≤ D`** and **`5 ≤ depth`**!
* `r = 125` low bits of `x`, **ANY `k`** → **`5 ≤ D`** and **`3 ≤ depth`**! -/
theorem secp256k1_lowBitOracle_milestones :
    (∀ H : LowBitOracleCircuit Secp256k1.p 60 0 (2 ^ 100),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 132 < H.maxDeg) ∧
    (∀ E : LowBitOracleExprCircuit Secp256k1.p 60 0 (2 ^ 100),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      133 ≤ E.maxDepth) ∧
    (∀ H : LowBitOracleCircuit Secp256k1.p 60 60 (2 ^ 100),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 12 < H.maxDeg) ∧
    (∀ k (H : LowBitOracleCircuit Secp256k1.p 124 0 k),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      21 ≤ H.maxDeg) ∧
    (∀ k (H : LowBitOracleCircuit Secp256k1.p 125 0 k),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg) ∧
    (∀ k (E : LowBitOracleExprCircuit Secp256k1.p 125 0 k),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      3 ≤ E.maxDepth) := by
  refine ⟨fun H hH => (secp256k1_lowBitOracle_strip_deg_floor (by decide) H hH).2,
    fun E hE => secp256k1_lowBitOracle_strip_depth_floor (by decide) E hE,
    fun H hH => (secp256k1_lowBitOracle_strip_deg_floor (by decide) H hH).2,
    ?_, ?_,
    fun k E hE => secp256k1_lowBitOracle_strip_depth_floor (by decide) E hE⟩
  · intro k H hH
    have hb := (secp256k1_lowBitOracle_strip_deg_floor (by decide) H hH).1
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * (124 + 0) + 1) * (6 * H.maxDeg + 2) + 2 ^ (124 + 0) ≤
        2 ^ (2 * 124 + 1) * (6 * 20 + 2) + 2 ^ 124 := by gcongr; omega
    have hcontra : 2 ^ (2 * 124 + 1) * (6 * 20 + 2) + 2 ^ 124 < Secp256k1.n - 1 := by decide
    omega
  · intro k H hH
    have hb := (secp256k1_lowBitOracle_strip_deg_floor (by decide) H hH).1
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * (125 + 0) + 1) * (6 * H.maxDeg + 2) + 2 ^ (125 + 0) ≤
        2 ^ (2 * 125 + 1) * (6 * 4 + 2) + 2 ^ 125 := by gcongr; omega
    have hcontra : 2 ^ (2 * 125 + 1) * (6 * 4 + 2) + 2 ^ 125 < Secp256k1.n - 1 := by decide
    omega

/-- **All Five 384-Bit `secp384k1` Low-`r`-Bit Arbitrary-Boolean-Oracle Floor (`∀ r_x + r_y ≤ 189`,
`∀ k : ℕ`):**
Even with unboundedly many `k` Boolean cuts reading the bottom `r_x + r_y ≤ 189` bits and
evaluating on stripped quotients `(x >> r_x, y >> r_y)`:
**`2 ^ (380 - 2 * (r_x + r_y)) < H.maxDeg`** and **`381 - 2 * (r_x + r_y) ≤ E.maxDepth`**! -/
theorem secp384k1_lowBitOracle_strip_deg_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {r_x r_y k : ℕ} (hr : r_x + r_y ≤ 189)
    (H : LowBitOracleCircuit c.p r_x r_y k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalStripOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    c.n - 1 ≤ 2 ^ (2 * (r_x + r_y) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (r_x + r_y) ∧
    2 ^ (380 - 2 * (r_x + r_y)) < H.maxDeg := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_lowBitOracle_strip_bound_sharp (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
    (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
  refine ⟨hb, ?_⟩
  have hR_le : 2 ^ (r_x + r_y) ≤ 2 ^ 189 := Nat.pow_le_pow_right (by decide) hr
  have hR2 : 2 * (2 ^ (r_x + r_y)) ^ 2 = 2 ^ (2 * (r_x + r_y) + 1) := by
    rw [← pow_mul, mul_comm (r_x + r_y) 2, pow_succ']
  have hb' : c.n - 1 ≤ 2 * (2 ^ (r_x + r_y)) ^ 2 * (6 * H.maxDeg + 2) + 3 * 2 ^ (r_x + r_y) := by
    rwa [hR2]
  have hprod := secp384k1_deg_floor_of_full_region_bound c hc hR_le hb'
  by_contra hle; push Not at hle
  have hmul : (2 ^ (r_x + r_y)) ^ 2 * H.maxDeg ≤ 2 ^ 380 := by
    calc (2 ^ (r_x + r_y)) ^ 2 * H.maxDeg
        ≤ (2 ^ (r_x + r_y)) ^ 2 * 2 ^ (380 - 2 * (r_x + r_y)) := Nat.mul_le_mul_left _ hle
      _ = 2 ^ (2 * (r_x + r_y)) * 2 ^ (380 - 2 * (r_x + r_y)) := by
          rw [← pow_mul, mul_comm (r_x + r_y) 2]
      _ = 2 ^ (2 * (r_x + r_y) + (380 - 2 * (r_x + r_y))) := (pow_add 2 _ _).symm
      _ = 2 ^ 380 := by congr 1; omega
  omega

theorem secp384k1_lowBitOracle_strip_depth_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {r_x r_y k : ℕ} (hr : r_x + r_y ≤ 189)
    (E : LowBitOracleExprCircuit c.p r_x r_y k)
    (hE : ∀ m : ℕ, 1 ≤ m → m < c.n →
      E.evalStripOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    381 - 2 * (r_x + r_y) ≤ E.maxDepth := by
  have hdeg := (secp384k1_lowBitOracle_strip_deg_floor c hc hn G hG_ne hG_ord hr E.toPolyCircuit
    (fun m hm1 hmn => E.evalStripOpt_eq_some_toPoly (hE m hm1 hmn))).2
  have hle := E.toPolyCircuit_maxDeg_le
  by_contra hlt; push Not at hlt
  have hpow : 2 ^ E.maxDepth ≤ 2 ^ (380 - 2 * (r_x + r_y)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Concrete `secp384k1` Low-`r`-Bit Arbitrary-Boolean-Oracle Milestones across ALL FIVE 384-bit
candidates (`r = 64, k = 2^{100} → 2^{252} < D, 253 ≤ depth`; `r = 188 → 21 ≤ D, 5 ≤ depth`;
`r = 189 → 5 ≤ D, 3 ≤ depth`)! -/
theorem secp384k1_lowBitOracle_milestones
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    (∀ H : LowBitOracleCircuit c.p 64 0 (2 ^ 100),
      (∀ m, 1 ≤ m → m < c.n →
        H.evalStripOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      2 ^ 252 < H.maxDeg) ∧
    (∀ E : LowBitOracleExprCircuit c.p 64 0 (2 ^ 100),
      (∀ m, 1 ≤ m → m < c.n →
        E.evalStripOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      253 ≤ E.maxDepth) ∧
    (∀ k (H : LowBitOracleCircuit c.p 188 0 k),
      (∀ m, 1 ≤ m → m < c.n →
        H.evalStripOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      21 ≤ H.maxDeg) ∧
    (∀ k (H : LowBitOracleCircuit c.p 189 0 k),
      (∀ m, 1 ≤ m → m < c.n →
        H.evalStripOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      5 ≤ H.maxDeg) := by
  have h188_189 :
      2 ^ (2 * 188 + 1) * (6 * 20 + 2) + 3 * 2 ^ 188 < c.n - 1 ∧
      2 ^ (2 * 189 + 1) * (6 * 4 + 2) + 3 * 2 ^ 189 < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨fun H hH => (secp384k1_lowBitOracle_strip_deg_floor c hc hn G hG_ne hG_ord
      (by decide) H hH).2,
    fun E hE => secp384k1_lowBitOracle_strip_depth_floor c hc hn G hG_ne hG_ord
      (by decide) E hE, ?_, ?_⟩
  · intro k H hH
    have hb := (secp384k1_lowBitOracle_strip_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).1
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * (188 + 0) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (188 + 0) ≤
        2 ^ (2 * 188 + 1) * (6 * 20 + 2) + 3 * 2 ^ 188 := by gcongr; omega
    have := h188_189.1
    omega
  · intro k H hH
    have hb := (secp384k1_lowBitOracle_strip_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).1
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * (189 + 0) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (189 + 0) ≤
        2 ^ (2 * 189 + 1) * (6 * 4 + 2) + 3 * 2 ^ 189 := by gcongr; omega
    have := h188_189.2
    omega

end Pillar1BirationalStrip

/-! ## Section 2 (Pillar 2): Smashing All the Way to `k = 512` / `768` Full `LSB` Bit-Extraction Cuts + `B`-Formula Banks & Bit-Offset Hybrids -/

section Pillar2FullBitRouted

/-! ### 2A. Exact Full-512-Bit / 768-Bit Encoding Universality & `FullBitRoutedRatCircuit p B` -/

/-- Whenever `p ≤ 2 ^ w`, extracting ALL `w` `LSB` bits of `x` and ALL `w` `LSB` bits of `y`
is injective on `ZMod p × ZMod p`. -/
theorem full_lsb_encoding_injective {p w : ℕ} [NeZero p] (hpw : p ≤ 2 ^ w) :
    Function.Injective (fun xy : ZMod p × ZMod p => (lsbSig w xy.1.val, lsbSig w xy.2.val)) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  rcases Prod.mk.inj h with ⟨hx, hy⟩
  have hxmod : x₁.val % 2 ^ w = x₂.val % 2 ^ w := (lsbSig_eq_iff_mod_two_pow_eq w _ _).mp hx
  have hymod : y₁.val % 2 ^ w = y₂.val % 2 ^ w := (lsbSig_eq_iff_mod_two_pow_eq w _ _).mp hy
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le x₁.val_lt hpw),
    Nat.mod_eq_of_lt (lt_of_lt_of_le x₂.val_lt hpw)] at hxmod
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le y₁.val_lt hpw),
    Nat.mod_eq_of_lt (lt_of_lt_of_le y₂.val_lt hpw)] at hymod
  exact Prod.ext (ZMod.val_injective p hxmod) (ZMod.val_injective p hymod)

/-- **512-Bit Full-`LSB` Router Universality on `secp256k1`:**
EVERY function `route : ZMod Secp256k1.p × ZMod Secp256k1.p → Fin B` factors through the 512-bit
raw `LSB` extraction `(lsbSig 256 x.val, lsbSig 256 y.val)`! Conversely, ANY 512-bit Boolean
router reading ALL 256 bits of `x` AND ALL 256 bits of `y` (`k = 512`, way past `k = 125`!)
defines a `route : ZMod Secp256k1.p × ZMod Secp256k1.p → Fin B`. -/
theorem secp256k1_full_512_bit_router_universal {B : ℕ}
    (route : ZMod Secp256k1.p × ZMod Secp256k1.p → Fin B) :
    ∃ bitRouter : (Fin 256 → Bool) × (Fin 256 → Bool) → Fin B,
      ∀ x y : ZMod Secp256k1.p,
        route (x, y) = bitRouter (lsbSig 256 x.val, lsbSig 256 y.val) := by
  classical
  by_cases hB : B = 0
  · subst hB
    exact Fin.elim0 (route (0, 0))
  · have hinj := full_lsb_encoding_injective (p := Secp256k1.p) (w := 256) (by decide)
    let enc := fun xy : ZMod Secp256k1.p × ZMod Secp256k1.p =>
      (lsbSig 256 xy.1.val, lsbSig 256 xy.2.val)
    refine ⟨fun bits =>
      if h : ∃ xy, enc xy = bits then route (Classical.choose h) else ⟨0, Nat.pos_of_ne_zero hB⟩,
      fun x y => ?_⟩
    have hex : ∃ xy, enc xy = enc (x, y) := ⟨(x, y), rfl⟩
    simp only [enc, hex, ↓reduceDIte]
    have hEq : Classical.choose hex = (x, y) := hinj (Classical.choose_spec hex)
    rw [hEq]

/-- **768-Bit Full-`LSB` Router Universality Across ALL FIVE `secp384k1` Candidates:**
Because `c.p ≤ 2 ^ 384`, every `route : ZMod c.p × ZMod c.p → Fin B` is an arbitrary 768-bit
Boolean router on ALL 384 `LSB` bits of `x` and ALL 384 `LSB` bits of `y`! -/
theorem secp384k1_full_768_bit_router_universal
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [NeZero c.p] {B : ℕ}
    (route : ZMod c.p × ZMod c.p → Fin B) :
    ∃ bitRouter : (Fin 384 → Bool) × (Fin 384 → Bool) → Fin B,
      ∀ x y : ZMod c.p,
        route (x, y) = bitRouter (lsbSig 384 x.val, lsbSig 384 y.val) := by
  classical
  by_cases hB : B = 0
  · subst hB
    exact Fin.elim0 (route (0, 0))
  · have hp384 : c.p ≤ 2 ^ 384 := by
      simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
    have hinj := full_lsb_encoding_injective (p := c.p) (w := 384) hp384
    let enc := fun xy : ZMod c.p × ZMod c.p => (lsbSig 384 xy.1.val, lsbSig 384 xy.2.val)
    refine ⟨fun bits =>
      if h : ∃ xy, enc xy = bits then route (Classical.choose h) else ⟨0, Nat.pos_of_ne_zero hB⟩,
      fun x y => ?_⟩
    have hex : ∃ xy, enc xy = enc (x, y) := ⟨(x, y), rfl⟩
    simp only [enc, hex, ↓reduceDIte]
    have hEq : Classical.choose hex = (x, y) := hinj (Classical.choose_spec hex)
    rw [hEq]

/-- **Full-Bit-Routed `B`-Formula Rational Circuit (`FullBitRoutedRatCircuit p B`):**
Allows **ALL raw bits of `x` AND ALL raw bits of `y`** (an arbitrary, uncomputable Boolean router
`route : ZMod p × ZMod p → Fin B` — 512 bits on `secp256k1`, 768 bits on `secp384k1`!) to route
each input into a bank of **`B` distinct rational expressions** `branch : Fin B → RatExpr p`. -/
structure FullBitRoutedRatCircuit (p B : ℕ) where
  route : ZMod p × ZMod p → Fin B
  branch : Fin B → RatExpr p

namespace FullBitRoutedRatCircuit

/-- Construct a `FullBitRoutedRatCircuit` directly from an explicit 512-bit Boolean router reading
ALL 256 `LSB` bits of `x` and ALL 256 `LSB` bits of `y`. -/
def of512BitRouter {p B : ℕ}
    (bitRouter : (Fin 256 → Bool) × (Fin 256 → Bool) → Fin B)
    (branch : Fin B → RatExpr p) : FullBitRoutedRatCircuit p B where
  route := fun xy => bitRouter (lsbSig 256 xy.1.val, lsbSig 256 xy.2.val)
  branch := branch

def evalOpt {p B : ℕ} [Fact p.Prime] (C : FullBitRoutedRatCircuit p B) (x y : ZMod p) :
    Option (ZMod p) :=
  (C.branch (C.route (x, y))).evalOpt x y

noncomputable def maxDeg {p B : ℕ} (C : FullBitRoutedRatCircuit p B) : ℕ :=
  Finset.univ.sup fun i : Fin B =>
    max (C.branch i).toRat.1.totalDegree (C.branch i).toRat.2.totalDegree

def maxDepth {p B : ℕ} (C : FullBitRoutedRatCircuit p B) : ℕ :=
  Finset.univ.sup fun i : Fin B => (C.branch i).depth

theorem branch_maxDeg_le {p B : ℕ} (C : FullBitRoutedRatCircuit p B) (i : Fin B) :
    max (C.branch i).toRat.1.totalDegree (C.branch i).toRat.2.totalDegree ≤ C.maxDeg :=
  Finset.le_sup
    (f := fun j : Fin B => max (C.branch j).toRat.1.totalDegree (C.branch j).toRat.2.totalDegree)
    (Finset.mem_univ i)

theorem maxDeg_le_two_pow_maxDepth {p B : ℕ} (C : FullBitRoutedRatCircuit p B) :
    C.maxDeg ≤ 2 ^ C.maxDepth := by
  unfold maxDeg maxDepth
  rw [Finset.sup_le_iff]
  intro i _
  exact le_trans (C.branch i).maxDegree_le_two_pow_depth
    (Nat.pow_le_pow_right (by decide)
      (Finset.le_sup (f := fun j : Fin B => (C.branch j).depth) (Finset.mem_univ i)))

end FullBitRoutedRatCircuit

/-- Polynomial-pair generalization of `FullBitRoutedRatCircuit`: arbitrary `(num, den)` banks of
size `B` routed by an arbitrary all-bits Boolean router `route : ZMod p × ZMod p → Fin B`. -/
structure FullBitRoutedRatBank (p B : ℕ) where
  route : ZMod p × ZMod p → Fin B
  num : Fin B → MvPolynomial (Fin 2) (ZMod p)
  den : Fin B → MvPolynomial (Fin 2) (ZMod p)

namespace FullBitRoutedRatBank

noncomputable def maxDeg {p B : ℕ} (C : FullBitRoutedRatBank p B) : ℕ :=
  Finset.univ.sup fun i : Fin B => max (C.num i).totalDegree (C.den i).totalDegree

theorem branch_maxDeg_le {p B : ℕ} (C : FullBitRoutedRatBank p B) (i : Fin B) :
    max (C.num i).totalDegree (C.den i).totalDegree ≤ C.maxDeg :=
  Finset.le_sup (f := fun j : Fin B => max (C.num j).totalDegree (C.den j).totalDegree)
    (Finset.mem_univ i)

noncomputable def evalOpt {p B : ℕ} [Fact p.Prime] (C : FullBitRoutedRatBank p B) (x y : ZMod p) :
    Option (ZMod p) :=
  let i := C.route (x, y)
  let q := MvPolynomial.eval ![x, y] (C.den i)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (C.num i) / q)

theorem evalOpt_eq_some_iff {p B : ℕ} [Fact p.Prime]
    (C : FullBitRoutedRatBank p B) (x y val : ZMod p) :
    C.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (C.den (C.route (x, y))) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (C.num (C.route (x, y))) /
        MvPolynomial.eval ![x, y] (C.den (C.route (x, y))) = val := by
  unfold evalOpt; dsimp only; split_ifs with hq <;> simp [hq]

end FullBitRoutedRatBank

/-- Exact embedding of `FullBitRoutedRatCircuit p B` into `FullBitRoutedRatBank p B`. -/
noncomputable def FullBitRoutedRatCircuit.toBank {p B : ℕ}
    (C : FullBitRoutedRatCircuit p B) : FullBitRoutedRatBank p B where
  route := C.route
  num := fun i => (C.branch i).toRat.1
  den := fun i => (C.branch i).toRat.2

theorem FullBitRoutedRatCircuit.toBank_maxDeg {p B : ℕ} (C : FullBitRoutedRatCircuit p B) :
    C.toBank.maxDeg = C.maxDeg := rfl

theorem FullBitRoutedRatCircuit.toBank_evalOpt {p B : ℕ} [Fact p.Prime]
    (C : FullBitRoutedRatCircuit p B) {x y val : ZMod p}
    (h : C.evalOpt x y = some val) :
    C.toBank.evalOpt x y = some val := by
  rw [FullBitRoutedRatBank.evalOpt_eq_some_iff]
  exact RatExpr.evalOpt_eq_div (C.branch (C.route (x, y))) x y val h

/-- **Master Full-Bit-Routed `B`-Formula Bank Bound on Any Prime-Order `j = 0` Curve:**
Even with ALL raw bits of `(x, y)` fed into an arbitrary router selecting among `B` rational
formulas:
1. Always (`n < 2p`): `n - 1 ≤ 2 * B ^ 2 * (6 * C.maxDeg + 2) + 3 * B`;
2. When `n < p`: `n - 1 ≤ 2 * B ^ 2 * (6 * C.maxDeg + 2) + B`! -/
theorem j0_fullBitRoutedBank_bound_sharp {p n B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (C : FullBitRoutedRatBank p B)
    (hC : ∀ m : ℕ, 1 ≤ m → m < n → C.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 * B ^ 2 * (6 * C.maxDeg + 2) + 3 * B ∧
    (n < p → n - 1 ≤ 2 * B ^ 2 * (6 * C.maxDeg + 2) + B) := by
  let sig : ℕ → Fin B := fun m => C.route (j0PtX G m, j0PtY G m)
  have hR : ((Finset.Icc 1 (n - 1)).image sig).card ≤ B := by
    calc ((Finset.Icc 1 (n - 1)).image sig).card
        ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = B := by simp
  exact j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig B C.maxDeg hR C.num C.den (fun i _ => C.branch_maxDeg_le i)
    (fun m hm1 hmn => (C.evalOpt_eq_some_iff _ _ _).mp (hC m hm1 hmn))

/-- **Bitcoin `secp256k1` Full-512-Bit Router Bank Floor (`∀ B ≤ 2 ^ 125`):**
Even with **ALL 512 bit-extraction cuts (`k = 512`, way past `k = 125`!)**, routing into ANY bank
of `B ≤ 2 ^ 125` rational formulas forces **`2 ^ 252 < B ^ 2 * C.maxDeg`** AND
**`2 ^ 252 < B ^ 2 * 2 ^ C.maxDepth`**! -/
theorem secp256k1_fullBitRouted_deg_floor {B : ℕ} (hB : B ≤ 2 ^ 125)
    (C : FullBitRoutedRatCircuit Secp256k1.p B)
    (hC : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤ 2 * B ^ 2 * (6 * C.maxDeg + 2) + B ∧
    2 ^ 252 < B ^ 2 * C.maxDeg ∧
    2 ^ 252 < B ^ 2 * 2 ^ C.maxDepth := by
  have hC' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      C.toBank.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]
    exact C.toBank_evalOpt (hC m hm1 hmn)
  have hb := (j0_fullBitRoutedBank_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) C.toBank hC').2 (by decide)
  rw [C.toBank_maxDeg] at hb
  have hprod := secp256k1_deg_floor_of_full_region_bound hB hb
  exact ⟨hb, hprod, lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ C.maxDeg_le_two_pow_maxDepth)⟩

/-- **Concrete Bitcoin `secp256k1` Full-512-Bit Router Milestones (`k = 512` cuts!):**
* `B = 1_000_000` formulas → **`2 ^ 212 < C.maxDeg`** and **`213 ≤ C.maxDepth`**;
* `B = 2 ^ 60` formulas → **`2 ^ 132 < C.maxDeg`** and **`133 ≤ C.maxDepth`**;
* `B = 2 ^ 124` formulas → **`21 ≤ C.maxDeg`** and **`5 ≤ C.maxDepth`**;
* `B = 2 ^ 125` formulas → **`5 ≤ C.maxDeg`** and **`3 ≤ C.maxDepth`**! -/
theorem secp256k1_fullBitRouted_milestones :
    (∀ C : FullBitRoutedRatCircuit Secp256k1.p 1_000_000,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 212 < C.maxDeg ∧ 213 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 60),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 132 < C.maxDeg ∧ 133 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 124),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      21 ≤ C.maxDeg ∧ 5 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 125),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ C.maxDeg ∧ 3 ≤ C.maxDepth) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    have hfl := secp256k1_fullBitRouted_deg_floor (by decide) C hC
    have hdeg : 2 ^ 212 < C.maxDeg := by
      by_contra hle; push Not at hle
      have hmul : 1_000_000 ^ 2 * C.maxDeg ≤ 1_000_000 ^ 2 * 2 ^ 212 := Nat.mul_le_mul_left _ hle
      have hcontra : 1_000_000 ^ 2 * 2 ^ 212 < 2 ^ 252 := by decide
      omega
    have hdep : 213 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 212 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hC
    have hfl := secp256k1_fullBitRouted_deg_floor (by decide) C hC
    have hdeg : 2 ^ 132 < C.maxDeg := by
      by_contra hle; push Not at hle
      have hmul : (2 ^ 60) ^ 2 * C.maxDeg ≤ (2 ^ 60) ^ 2 * 2 ^ 132 := Nat.mul_le_mul_left _ hle
      have hEq : (2 ^ 60) ^ 2 * 2 ^ 132 = 2 ^ 252 := by decide
      omega
    have hdep : 133 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 132 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hC
    have hfl := secp256k1_fullBitRouted_deg_floor (by decide) C hC
    have hdeg : 21 ≤ C.maxDeg := by
      by_contra hlt; push Not at hlt
      have hsmall : 2 * (2 ^ 124) ^ 2 * (6 * C.maxDeg + 2) + 2 ^ 124 ≤
          2 * (2 ^ 124) ^ 2 * (6 * 20 + 2) + 2 ^ 124 := by gcongr; omega
      have hcontra : 2 * (2 ^ 124) ^ 2 * (6 * 20 + 2) + 2 ^ 124 < Secp256k1.n - 1 := by decide
      omega
    have hdep : 5 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hC
    have hfl := secp256k1_fullBitRouted_deg_floor (by decide) C hC
    have hdeg : 5 ≤ C.maxDeg := by
      by_contra hlt; push Not at hlt
      have hsmall : 2 * (2 ^ 125) ^ 2 * (6 * C.maxDeg + 2) + 2 ^ 125 ≤
          2 * (2 ^ 125) ^ 2 * (6 * 4 + 2) + 2 ^ 125 := by gcongr; omega
      have hcontra : 2 * (2 ^ 125) ^ 2 * (6 * 4 + 2) + 2 ^ 125 < Secp256k1.n - 1 := by decide
      omega
    have hdep : 3 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩

/-- **All Five 384-Bit `secp384k1` Full-768-Bit Router Bank Floor (`∀ B ≤ 2 ^ 189`):**
Even with ALL 768 bit-extraction cuts, routing into ANY bank of `B ≤ 2 ^ 189` rational formulas
forces **`2 ^ 380 < B ^ 2 * C.maxDeg`** and **`2 ^ 380 < B ^ 2 * 2 ^ C.maxDepth`** across ALL
FIVE 384-bit candidates! -/
theorem secp384k1_fullBitRouted_deg_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {B : ℕ} (hB : B ≤ 2 ^ 189)
    (C : FullBitRoutedRatCircuit c.p B)
    (hC : ∀ m : ℕ, 1 ≤ m → m < c.n →
      C.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    c.n - 1 ≤ 2 * B ^ 2 * (6 * C.maxDeg + 2) + 3 * B ∧
    2 ^ 380 < B ^ 2 * C.maxDeg ∧
    2 ^ 380 < B ^ 2 * 2 ^ C.maxDepth := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_fullBitRoutedBank_bound_sharp (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
    (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2
    C.toBank (fun m hm1 hmn => C.toBank_evalOpt (hC m hm1 hmn))).1
  rw [C.toBank_maxDeg] at hb
  have hprod := secp384k1_deg_floor_of_full_region_bound c hc hB hb
  exact ⟨hb, hprod, lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ C.maxDeg_le_two_pow_maxDepth)⟩

/-- Concrete `secp384k1` Full-768-Bit Router Milestones across ALL FIVE 384-bit candidates:
* `B = 1_000_000` → **`2 ^ 340 < C.maxDeg`** and **`341 ≤ C.maxDepth`**;
* `B = 2 ^ 64` → **`2 ^ 252 < C.maxDeg`** and **`253 ≤ C.maxDepth`**;
* `B = 2 ^ 188` → **`21 ≤ C.maxDeg`** and **`5 ≤ C.maxDepth`**;
* `B = 2 ^ 189` → **`5 ≤ C.maxDeg`** and **`3 ≤ C.maxDepth`**! -/
theorem secp384k1_fullBitRouted_milestones
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    (∀ C : FullBitRoutedRatCircuit c.p 1_000_000,
      (∀ m, 1 ≤ m → m < c.n →
        C.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      2 ^ 340 < C.maxDeg ∧ 341 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedRatCircuit c.p (2 ^ 64),
      (∀ m, 1 ≤ m → m < c.n →
        C.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      2 ^ 252 < C.maxDeg ∧ 253 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedRatCircuit c.p (2 ^ 188),
      (∀ m, 1 ≤ m → m < c.n →
        C.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      21 ≤ C.maxDeg ∧ 5 ≤ C.maxDepth) ∧
    (∀ C : FullBitRoutedRatCircuit c.p (2 ^ 189),
      (∀ m, 1 ≤ m → m < c.n →
        C.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
          (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
      5 ≤ C.maxDeg ∧ 3 ≤ C.maxDepth) := by
  have h188_189 :
      2 * (2 ^ 188) ^ 2 * (6 * 20 + 2) + 3 * 2 ^ 188 < c.n - 1 ∧
      2 * (2 ^ 189) ^ 2 * (6 * 4 + 2) + 3 * 2 ^ 189 < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    have hfl := secp384k1_fullBitRouted_deg_floor c hc hn G hG_ne hG_ord (by decide) C hC
    have hdeg : 2 ^ 340 < C.maxDeg := by
      by_contra hle; push Not at hle
      have hmul := Nat.mul_le_mul_left (1_000_000 ^ 2) hle
      have hcontra : 1_000_000 ^ 2 * 2 ^ 340 < 2 ^ 380 := by norm_num
      omega
    have hdep : 341 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 340 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hC
    have hfl := secp384k1_fullBitRouted_deg_floor c hc hn G hG_ne hG_ord (by decide) C hC
    have hdeg : 2 ^ 252 < C.maxDeg := by
      by_contra hle; push Not at hle
      have hmul := Nat.mul_le_mul_left ((2 ^ 64) ^ 2) hle
      have hEq : (2 ^ 64) ^ 2 * 2 ^ 252 = 2 ^ 380 := by norm_num
      omega
    have hdep : 253 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hC
    have hfl := secp384k1_fullBitRouted_deg_floor c hc hn G hG_ne hG_ord (by decide) C hC
    have hdeg : 21 ≤ C.maxDeg := by
      by_contra hlt; push Not at hlt
      have hsmall : 2 * (2 ^ 188) ^ 2 * (6 * C.maxDeg + 2) + 3 * 2 ^ 188 ≤
          2 * (2 ^ 188) ^ 2 * (6 * 20 + 2) + 3 * 2 ^ 188 := by gcongr; omega
      have := h188_189.1
      omega
    have hdep : 5 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩
  · intro C hC
    have hfl := secp384k1_fullBitRouted_deg_floor c hc hn G hG_ne hG_ord (by decide) C hC
    have hdeg : 5 ≤ C.maxDeg := by
      by_contra hlt; push Not at hlt
      have hsmall : 2 * (2 ^ 189) ^ 2 * (6 * C.maxDeg + 2) + 3 * 2 ^ 189 ≤
          2 * (2 ^ 189) ^ 2 * (6 * 4 + 2) + 3 * 2 ^ 189 := by gcongr; omega
      have := h188_189.2
      omega
    have hdep : 3 ≤ C.maxDepth := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ C.maxDepth ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.maxDeg_le_two_pow_maxDepth
      omega
    exact ⟨hdeg, hdep⟩

/-! ### 2B. Additive & Affine Bit-Offset Hybrids (`a(bits(x, y)) * R_i(x, y) + c(bits(x, y))`) -/

/-- **Additive / Affine Bit-Offset Hybrid Circuit (`AffineBitOffsetHybrid p B₀`):**
A bank of `B₀` smooth rational sheets `branch : Fin B₀ → RatExpr p` selected by an arbitrary
all-bits router `route`, followed by an arbitrary all-bits affine field correction
`scale(x, y) * R_{route(x, y)}(x, y) + offset(x, y)` (specializing to pure additive bit-offset
hybrids `R(x, y) + c(bits(x, y))` when `scale ≡ 1` and `B₀ = 1`!). -/
structure AffineBitOffsetHybrid (p B₀ : ℕ) where
  route : ZMod p × ZMod p → Fin B₀
  branch : Fin B₀ → RatExpr p
  scale : ZMod p × ZMod p → ZMod p
  offset : ZMod p × ZMod p → ZMod p

namespace AffineBitOffsetHybrid

/-- Convenience constructor for pure additive bit-offset hybrids `R_i(x, y) + offset(x, y)`. -/
def ofAdditive {p B₀ : ℕ} (route : ZMod p × ZMod p → Fin B₀) (branch : Fin B₀ → RatExpr p)
    (offset : ZMod p × ZMod p → ZMod p) : AffineBitOffsetHybrid p B₀ where
  route := route
  branch := branch
  scale := fun _ => 1
  offset := offset

def evalOpt {p B₀ : ℕ} [Fact p.Prime] (H : AffineBitOffsetHybrid p B₀) (x y : ZMod p) :
    Option (ZMod p) :=
  match (H.branch (H.route (x, y))).evalOpt x y with
  | none => none
  | some v => some (H.scale (x, y) * v + H.offset (x, y))

noncomputable def maxDeg {p B₀ : ℕ} (H : AffineBitOffsetHybrid p B₀) : ℕ :=
  Finset.univ.sup fun i : Fin B₀ =>
    max (H.branch i).toRat.1.totalDegree (H.branch i).toRat.2.totalDegree

def maxDepth {p B₀ : ℕ} (H : AffineBitOffsetHybrid p B₀) : ℕ :=
  Finset.univ.sup fun i : Fin B₀ => (H.branch i).depth

theorem branch_maxDeg_le {p B₀ : ℕ} (H : AffineBitOffsetHybrid p B₀) (i : Fin B₀) :
    max (H.branch i).toRat.1.totalDegree (H.branch i).toRat.2.totalDegree ≤ H.maxDeg :=
  Finset.le_sup
    (f := fun j : Fin B₀ => max (H.branch j).toRat.1.totalDegree (H.branch j).toRat.2.totalDegree)
    (Finset.mem_univ i)

theorem maxDeg_le_two_pow_maxDepth {p B₀ : ℕ} (H : AffineBitOffsetHybrid p B₀) :
    H.maxDeg ≤ 2 ^ H.maxDepth := by
  unfold maxDeg maxDepth
  rw [Finset.sup_le_iff]
  intro i _
  exact le_trans (H.branch i).maxDegree_le_two_pow_depth
    (Nat.pow_le_pow_right (by decide)
      (Finset.le_sup (f := fun j : Fin B₀ => (H.branch j).depth) (Finset.mem_univ i)))

end AffineBitOffsetHybrid

/-- Constant affine combination `α · P + γ · Q` NEVER increases `max deg(P) deg(Q)`. -/
theorem totalDegree_affine_comb_le {p : ℕ} (α γ : ZMod p) (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    (MvPolynomial.C α * P + MvPolynomial.C γ * Q).totalDegree ≤
      max P.totalDegree Q.totalDegree := by
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · calc (MvPolynomial.C α * P).totalDegree
        ≤ (MvPolynomial.C α).totalDegree + P.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = P.totalDegree := by simp
      _ ≤ max P.totalDegree Q.totalDegree := le_max_left _ _
  · calc (MvPolynomial.C γ * Q).totalDegree
        ≤ (MvPolynomial.C γ).totalDegree + Q.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = Q.totalDegree := by simp
      _ ≤ max P.totalDegree Q.totalDegree := le_max_right _ _

/-- **Master Affine Bit-Offset Hybrid Bound on Any Prime-Order `j = 0` Curve:**
If the arbitrary all-bits pair `(scale, offset)` takes at most `C` distinct values across the curve
points `{1, ..., n - 1}`, then the hybrid circuit satisfies the exact sharp Riemann–Roch bound
with `R = B₀ * C` and **ZERO degree inflation**! -/
theorem j0_affineBitOffset_bound_sharp {p n B₀ C : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : AffineBitOffsetHybrid p B₀)
    (hC_card : ((Finset.Icc 1 (n - 1)).image fun m =>
      (H.scale (j0PtX G m, j0PtY G m), H.offset (j0PtX G m, j0PtY G m))).card ≤ C)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 * (B₀ * C) ^ 2 * (6 * H.maxDeg + 2) + 3 * (B₀ * C) ∧
    (n < p → n - 1 ≤ 2 * (B₀ * C) ^ 2 * (6 * H.maxDeg + 2) + (B₀ * C)) := by
  let Ω := Finset.Icc 1 (n - 1)
  let ac : ℕ → ZMod p × ZMod p :=
    fun m => (H.scale (j0PtX G m, j0PtY G m), H.offset (j0PtX G m, j0PtY G m))
  let sig : ℕ → Fin B₀ × (ZMod p × ZMod p) :=
    fun m => (H.route (j0PtX G m, j0PtY G m), ac m)
  have hsub : Ω.image sig ⊆ (Finset.univ : Finset (Fin B₀)) ×ˢ (Ω.image ac) := by
    intro s hs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩
  have hR : (Ω.image sig).card ≤ B₀ * C := by
    calc (Ω.image sig).card
        ≤ ((Finset.univ : Finset (Fin B₀)) ×ˢ (Ω.image ac)).card := Finset.card_le_card hsub
      _ = B₀ * (Ω.image ac).card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ B₀ * C := Nat.mul_le_mul_left B₀ hC_card
  let num : Fin B₀ × (ZMod p × ZMod p) → MvPolynomial (Fin 2) (ZMod p) := fun r =>
    MvPolynomial.C r.2.1 * (H.branch r.1).toRat.1 + MvPolynomial.C r.2.2 * (H.branch r.1).toRat.2
  let den : Fin B₀ × (ZMod p × ZMod p) → MvPolynomial (Fin 2) (ZMod p) := fun r =>
    (H.branch r.1).toRat.2
  have hdeg : ∀ r ∈ Ω.image sig, max (num r).totalDegree (den r).totalDegree ≤ H.maxDeg := by
    intro r _
    refine max_le ?_ (le_trans (le_max_right _ _) (H.branch_maxDeg_le r.1))
    exact le_trans (totalDegree_affine_comb_le r.2.1 r.2.2 _ _) (H.branch_maxDeg_le r.1)
  have hmatch : ∀ m : ℕ, 1 ≤ m → m < n → J0RatMatchesAt G (num (sig m)) (den (sig m)) m := by
    intro m hm1 hmn
    have hev := hH m hm1 hmn
    unfold AffineBitOffsetHybrid.evalOpt at hev
    cases hbr : (H.branch (H.route (j0PtX G m, j0PtY G m))).evalOpt (j0PtX G m) (j0PtY G m) with
    | none => simp [hbr] at hev
    | some v =>
      rw [hbr] at hev
      have hval : H.scale (j0PtX G m, j0PtY G m) * v + H.offset (j0PtX G m, j0PtY G m) =
          (m : ZMod p) := Option.some.inj hev
      obtain ⟨hq_ne, hdiv⟩ := RatExpr.evalOpt_eq_div _ (j0PtX G m) (j0PtY G m) v hbr
      refine ⟨hq_ne, ?_⟩
      dsimp only [num, den, sig, ac]
      simp only [map_add, map_mul, MvPolynomial.eval_C]
      rw [← hval, ← hdiv]
      field_simp [hq_ne]
  exact j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig (B₀ * C) H.maxDeg hR num den hdeg hmatch

/-- **Bitcoin `secp256k1` Affine Bit-Offset Hybrid Floor (`B₀ * C ≤ 2 ^ 125`):**
**`2 ^ 252 < (B₀ * C) ^ 2 * H.maxDeg`** and **`2 ^ 252 < (B₀ * C) ^ 2 * 2 ^ H.maxDepth`**! -/
theorem secp256k1_affineBitOffset_deg_floor {B₀ C : ℕ} (hBC : B₀ * C ≤ 2 ^ 125)
    (H : AffineBitOffsetHybrid Secp256k1.p B₀)
    (hC_card : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      (H.scale (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
        H.offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))).card ≤ C)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ 252 < (B₀ * C) ^ 2 * H.maxDeg ∧
    2 ^ 252 < (B₀ * C) ^ 2 * 2 ^ H.maxDepth := by
  have hC' : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      (H.scale (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m),
        H.offset (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m))).card ≤ C := by
    have heq : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
        (H.scale (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m),
          H.offset (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m))) =
        ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
          (H.scale (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
            H.offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))) := by
      refine Finset.image_congr fun m hm => ?_
      have hi := Finset.mem_Icc.mp hm
      rcases secp256k1_j0Pt_eq_pt hi.1 (by omega) with ⟨hx, hy⟩
      rw [hx, hy]
    rw [heq]; exact hC_card
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_affineBitOffset_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) H hC' hH').2 (by decide)
  have hprod := secp256k1_deg_floor_of_full_region_bound hBC hb
  exact ⟨hprod, lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ H.maxDeg_le_two_pow_maxDepth)⟩

/-- **Single Smooth Rational Sheet + Arbitrary 512-Bit Low-Bit Offset `c(x, y) ∈ [0, C)`:**
Even if a single smooth rational formula `R(x, y)` is corrected by an ARBITRARY all-512-bit
Boolean offset `c(x, y) ∈ [0, C)` (`C ≤ 2 ^ 125`), `R` MUST satisfy
**`2 ^ 252 < C ^ 2 * max R.toRat.1.totalDegree R.toRat.2.totalDegree`**!
In particular, at `C = 2 ^ 60` (`c(x, y) ∈ [0, 2^60)`), **`2 ^ 132 < deg(R)`** and
**`133 ≤ R.depth`**! -/
theorem secp256k1_singleSheet_plus_lowBitOffset_floor {C : ℕ} (hC : C ≤ 2 ^ 125)
    (R : RatExpr Secp256k1.p)
    (offset : ZMod Secp256k1.p × ZMod Secp256k1.p → ℕ)
    (hoff_lt : ∀ xy, offset xy < C)
    (hmatch : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      ∃ v : ZMod Secp256k1.p,
        R.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some v ∧
        v + (offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m) : ZMod Secp256k1.p) =
          (m : ZMod Secp256k1.p)) :
    2 ^ 252 < C ^ 2 * max R.toRat.1.totalDegree R.toRat.2.totalDegree ∧
    2 ^ 252 < C ^ 2 * 2 ^ R.depth := by
  let H : AffineBitOffsetHybrid Secp256k1.p 1 :=
    AffineBitOffsetHybrid.ofAdditive (fun _ => ⟨0, by decide⟩) (fun _ => R)
      (fun xy => (offset xy : ZMod Secp256k1.p))
  have hcard : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      (H.scale (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
        H.offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))).card ≤ C := by
    let f : ℕ → ZMod Secp256k1.p × ZMod Secp256k1.p := fun t => (1, (t : ZMod Secp256k1.p))
    have hsub : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
        (H.scale (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
          H.offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))) ⊆
        (Finset.range C).image f := by
      intro p hp
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_image.mpr ⟨offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
        Finset.mem_range.mpr (hoff_lt _), rfl⟩
    calc _ ≤ ((Finset.range C).image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.range C).card := Finset.card_image_le
      _ = C := Finset.card_range C
  have hHeval : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p) := by
    intro m hm1 hmn
    obtain ⟨v, hv, hsum⟩ := hmatch m hm1 hmn
    dsimp only [H, AffineBitOffsetHybrid.ofAdditive, AffineBitOffsetHybrid.evalOpt]
    rw [hv]
    dsimp only
    rw [one_mul, hsum]
  have hfl := secp256k1_affineBitOffset_deg_floor (B₀ := 1) (C := C) (by simpa using hC) H hcard hHeval
  have hdeg_eq : H.maxDeg = max R.toRat.1.totalDegree R.toRat.2.totalDegree := by
    unfold AffineBitOffsetHybrid.maxDeg
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro i _; exact le_rfl
    · exact Finset.le_sup
        (f := fun i : Fin 1 => max (H.branch i).toRat.1.totalDegree (H.branch i).toRat.2.totalDegree)
        (Finset.mem_univ ⟨0, by decide⟩)
  have hdep_eq : H.maxDepth = R.depth := by
    unfold AffineBitOffsetHybrid.maxDepth
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro i _; exact le_rfl
    · exact Finset.le_sup (f := fun i : Fin 1 => (H.branch i).depth) (Finset.mem_univ ⟨0, by decide⟩)
  simpa [hdeg_eq, hdep_eq] using hfl

/-- Concrete `60`-bit additive bit-offset milestone: a smooth rational sheet `R(x, y)` PLUS an
arbitrary all-512-bit Boolean offset `c(x, y) ∈ [0, 2^60)` STILL forces **`2 ^ 132 < deg(R)`**
and **`133 ≤ R.depth`**! -/
theorem secp256k1_singleSheet_plus_60bit_offset_floor
    (R : RatExpr Secp256k1.p)
    (offset : ZMod Secp256k1.p × ZMod Secp256k1.p → ℕ)
    (hoff_lt : ∀ xy, offset xy < 2 ^ 60)
    (hmatch : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      ∃ v : ZMod Secp256k1.p,
        R.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some v ∧
        v + (offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m) : ZMod Secp256k1.p) =
          (m : ZMod Secp256k1.p)) :
    2 ^ 132 < max R.toRat.1.totalDegree R.toRat.2.totalDegree ∧ 133 ≤ R.depth := by
  have hfl := secp256k1_singleSheet_plus_lowBitOffset_floor (C := 2 ^ 60) (by decide)
    R offset hoff_lt hmatch
  have hdeg : 2 ^ 132 < max R.toRat.1.totalDegree R.toRat.2.totalDegree := by
    by_contra hle; push Not at hle
    have hmul := Nat.mul_le_mul_left ((2 ^ 60) ^ 2) hle
    have hEq : (2 ^ 60) ^ 2 * 2 ^ 132 = 2 ^ 252 := by decide
    omega
  have hdep : 133 ≤ R.depth := by
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ R.depth ≤ 2 ^ 132 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := R.maxDegree_le_two_pow_depth
    omega
  exact ⟨hdeg, hdep⟩

private theorem card_image_pair_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (Ω : Finset α) (f : α → β) (g : α → γ) :
    (Ω.image fun a => (f a, g a)).card ≤ (Ω.image f).card * (Ω.image g).card := by
  have hsub : (Ω.image fun a => (f a, g a)) ⊆ (Ω.image f) ×ˢ (Ω.image g) := by
    intro xy hxy
    rcases Finset.mem_image.mp hxy with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_product])

/-- Separate multiplicative-scale (`|range scale| ≤ A`) and additive-offset (`|range offset| ≤ C`)
bound for `AffineBitOffsetHybrid Secp256k1.p B₀`: whenever `B₀ * A * C ≤ 2 ^ 125`,
**`2 ^ 252 < (B₀ * A * C) ^ 2 * H.maxDeg`**! -/
theorem secp256k1_affineBitOffset_separate_deg_floor {B₀ A C : ℕ} (hBAC : B₀ * A * C ≤ 2 ^ 125)
    (H : AffineBitOffsetHybrid Secp256k1.p B₀)
    (hA : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      H.scale (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m)).card ≤ A)
    (hC : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      H.offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m)).card ≤ C)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ 252 < (B₀ * A * C) ^ 2 * H.maxDeg ∧
    2 ^ 252 < (B₀ * A * C) ^ 2 * 2 ^ H.maxDepth := by
  have hAC : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      (H.scale (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
        H.offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))).card ≤ A * C :=
    le_trans (card_image_pair_le _ _ _) (Nat.mul_le_mul hA hC)
  have hfl := secp256k1_affineBitOffset_deg_floor (B₀ := B₀) (C := A * C)
    (by simpa [mul_assoc] using hBAC) H hAC hH
  simpa [mul_assoc] using hfl

/-- **All Five 384-Bit `secp384k1` Affine Bit-Offset Hybrid Floor (`B₀ * C ≤ 2 ^ 189`):**
**`2 ^ 380 < (B₀ * C) ^ 2 * H.maxDeg`** and **`2 ^ 380 < (B₀ * C) ^ 2 * 2 ^ H.maxDepth`**! -/
theorem secp384k1_affineBitOffset_deg_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {B₀ C : ℕ} (hBC : B₀ * C ≤ 2 ^ 189)
    (H : AffineBitOffsetHybrid c.p B₀)
    (hC_card : ((Finset.Icc 1 (c.n - 1)).image fun m =>
      (H.scale (j0PtX (b := (c.b : ZMod c.p)) G m, j0PtY (b := (c.b : ZMod c.p)) G m),
        H.offset (j0PtX (b := (c.b : ZMod c.p)) G m, j0PtY (b := (c.b : ZMod c.p)) G m))).card ≤ C)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    2 ^ 380 < (B₀ * C) ^ 2 * H.maxDeg ∧
    2 ^ 380 < (B₀ * C) ^ 2 * 2 ^ H.maxDepth := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_affineBitOffset_bound_sharp (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
    (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2
    H hC_card hH).1
  have hprod := secp384k1_deg_floor_of_full_region_bound c hc hBC hb
  exact ⟨hprod, lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ H.maxDeg_le_two_pow_maxDepth)⟩

end Pillar2FullBitRouted

/-! ## Section 3 (Pillar 3): Exact `k = 128` Strip-Equidistribution Wall & Cross-Strip Necessity -/

section Pillar3K128WallAndCrossStrip

/-! ### 3A. Exact `maxDeg = 0` Upper Bound at `B = 2^{257}` (`256` `LSB` Bits of `x` + `1` `y`-Sign Bit) -/

/-- On `secp256k1`, the SEC 1 compressed key `(ptX m, (ptY m).val % 2)` uniquely determines every
nonzero scalar `m ∈ [1, Secp256k1.n - 1]`. -/
theorem secp256k1_x_and_yParity_injective {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₁n : m₁ < Secp256k1.n)
    (hm₂ : 1 ≤ m₂) (hm₂n : m₂ < Secp256k1.n)
    (hX : AlgebraicFloor.ptX m₁ = AlgebraicFloor.ptX m₂)
    (hYpar : (AlgebraicFloor.ptY m₁).val % 2 = (AlgebraicFloor.ptY m₂).val % 2) :
    m₁ = m₂ := by
  obtain ⟨hns₁, hP₁, hy₁, _⟩ := AlgebraicFloor.pt_spec hm₁ hm₁n
  obtain ⟨hns₂, hP₂, hy₂, _⟩ := AlgebraicFloor.pt_spec hm₂ hm₂n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns₁) (h₂ := hns₂)).mp hX
  rw [← hP₁, ← hP₂] at hiff
  rcases hiff with heq | hneg
  · have hsub : (m₁ : ZMod Secp256k1.n) • Secp256k1.gen =
        (m₂ : ZMod Secp256k1.n) • Secp256k1.gen := by
      ext
      rw [Secp256k1.zmod_smul_gen_val, Secp256k1.zmod_smul_gen_val, ZMod.val_natCast,
        ZMod.val_natCast, Nat.mod_eq_of_lt hm₁n, Nat.mod_eq_of_lt hm₂n]
      exact heq
    have hz : (m₁ : ZMod Secp256k1.n) = (m₂ : ZMod Secp256k1.n) :=
      Secp256k1.smul_gen_bijective.1 hsub
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast_of_lt hm₁n, ZMod.val_natCast_of_lt hm₂n] at hv
  · exfalso
    have hneg_eq : m₁ • Secp256k1.G = (Secp256k1.n - m₂) • Secp256k1.G := by
      have hsum : (Secp256k1.n - m₂) • Secp256k1.G + m₂ • Secp256k1.G = 0 := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hm₂n), Secp256k1.n_nsmul_G]
      rw [hneg]
      exact (eq_neg_of_add_eq_zero_left hsum).symm
    obtain ⟨hns', hP', _, _⟩ := AlgebraicFloor.pt_spec (k := Secp256k1.n - m₂) (by omega) (by omega)
    rw [hP₁, hP'] at hneg_eq
    have hy_eq : AlgebraicFloor.ptY m₁ = AlgebraicFloor.ptY (Secp256k1.n - m₂) :=
      ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hneg_eq).2
    rw [hy_eq, (AlgebraicFloor.pt_neg hm₂ hm₂n).2] at hYpar
    have hlt : (AlgebraicFloor.ptY m₂).val < Secp256k1.p := (AlgebraicFloor.ptY m₂).val_lt
    have hval_neg : (-AlgebraicFloor.ptY m₂).val = Secp256k1.p - (AlgebraicFloor.ptY m₂).val := by
      have hpos : 0 < (AlgebraicFloor.ptY m₂).val :=
        Nat.pos_of_ne_zero fun h0 => hy₂ ((ZMod.val_eq_zero _).mp h0)
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
    rw [hval_neg] at hYpar
    have hp_odd : Secp256k1.p % 2 = 1 := by decide
    omega

/-- **Exact `maxDeg = 0` Upper Bound at `k = 256` `LSB` Cuts + `1` `y`-Sign Cut (`B = 2^{257}`):**
Proves that once `B = 2 ^ 257` distinct formulas are permitted (one constant per `(x, y_parity)`
compressed public key), BOTH `FullBitRoutedRatCircuit Secp256k1.p (2 ^ 257)` AND a pure
`LSB`-cut `HybridAlgBoolCircuit Secp256k1.p 257` (using ONLY the 256 `LSB` bits of `x` plus the
1 parity bit of `y`) solve exact `secp256k1` ECDLP with **`maxDeg = 0`** and **`maxDepth = 0`**! -/
theorem lsb_full_256_plus_ysign_deg0_upper_bound :
    (∃ C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 257),
      C.maxDeg = 0 ∧ C.maxDepth = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) ∧
    (∃ H : HybridAlgBoolCircuit Secp256k1.p 257,
      (∀ (j : Fin 257) (xy : ZMod Secp256k1.p × ZMod Secp256k1.p),
        H.cuts j xy = if j.val < 256 then xy.1.val.testBit j.val else xy.2.val.testBit 0) ∧
      H.maxDeg = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) := by
  classical
  have hcode_lt : ∀ x y : ZMod Secp256k1.p, 2 * x.val + y.val % 2 < 2 ^ 257 := by
    intro x y
    have hx : x.val < Secp256k1.p := x.val_lt
    have hp : Secp256k1.p < 2 ^ 256 := Secp256k1.p_bit_bounds.2
    have hy : y.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hpow : 2 ^ 257 = 2 * 2 ^ 256 := by decide
    omega
  let code : ZMod Secp256k1.p × ZMod Secp256k1.p → Fin (2 ^ 257) :=
    fun xy => ⟨2 * xy.1.val + xy.2.val % 2, hcode_lt xy.1 xy.2⟩
  let lookup : Fin (2 ^ 257) → ZMod Secp256k1.p := fun idx =>
    if h : ∃ m, 1 ≤ m ∧ m < Secp256k1.n ∧ code (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m) = idx
    then ((Classical.choose h : ℕ) : ZMod Secp256k1.p)
    else 0
  have hlookup : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      lookup (code (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m)) = (m : ZMod Secp256k1.p) := by
    intro m hm1 hmn
    have hex : ∃ m', 1 ≤ m' ∧ m' < Secp256k1.n ∧
        code (AlgebraicFloor.ptX m', AlgebraicFloor.ptY m') =
          code (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m) := ⟨m, hm1, hmn, rfl⟩
    simp only [lookup, hex, ↓reduceDIte]
    obtain ⟨hm'1, hm'n, hcode_eq⟩ := Classical.choose_spec hex
    have hval_eq : 2 * (AlgebraicFloor.ptX (Classical.choose hex)).val +
        (AlgebraicFloor.ptY (Classical.choose hex)).val % 2 =
        2 * (AlgebraicFloor.ptX m).val + (AlgebraicFloor.ptY m).val % 2 :=
      congrArg Fin.val hcode_eq
    have hx_val : (AlgebraicFloor.ptX (Classical.choose hex)).val = (AlgebraicFloor.ptX m).val := by
      omega
    have hy_par : (AlgebraicFloor.ptY (Classical.choose hex)).val % 2 =
        (AlgebraicFloor.ptY m).val % 2 := by omega
    have hm_eq := secp256k1_x_and_yParity_injective hm'1 hm'n hm1 hmn
      (ZMod.val_injective Secp256k1.p hx_val) hy_par
    rw [hm_eq]
  constructor
  · let C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 257) := {
      route := code
      branch := fun idx => .const (lookup idx)
    }
    refine ⟨C, ?_, ?_, fun m hm1 hmn => ?_⟩
    · apply Nat.le_zero.mp
      unfold FullBitRoutedRatCircuit.maxDeg
      rw [Finset.sup_le_iff]
      intro i _; simp [C, RatExpr.toRat]
    · apply Nat.le_zero.mp
      unfold FullBitRoutedRatCircuit.maxDepth
      rw [Finset.sup_le_iff]
      intro i _; simp [C, RatExpr.depth]
    · simp only [FullBitRoutedRatCircuit.evalOpt, C, RatExpr.evalOpt, hlookup m hm1 hmn]
  · let bitsToIdx : (Fin 257 → Bool) → Fin (2 ^ 257) := fun b =>
      ⟨2 * lsbWitness 256 (fun j : Fin 256 => b ⟨j.val, by omega⟩) +
          if b ⟨256, by decide⟩ then 1 else 0, by
        have hlt := lsbWitness_lt 256 (fun j : Fin 256 => b ⟨j.val, by omega⟩)
        have hpow : 2 ^ 257 = 2 * 2 ^ 256 := by decide
        cases b ⟨256, by decide⟩ <;> simp <;> omega⟩
    let H : HybridAlgBoolCircuit Secp256k1.p 257 := {
      cuts := fun j xy => if j.val < 256 then xy.1.val.testBit j.val else xy.2.val.testBit 0
      num := fun b => MvPolynomial.C (lookup (bitsToIdx b))
      den := fun _ => 1
    }
    refine ⟨H, fun j xy => rfl, ?_, fun m hm1 hmn => ?_⟩
    · apply Nat.le_zero.mp
      rw [HybridAlgBoolCircuit.maxDeg_le_iff]
      intro b; simp [H]
    · rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
      refine ⟨by simp [H], ?_⟩
      simp only [H, map_one, div_one, MvPolynomial.eval_C]
      have hidx : bitsToIdx (H.signature (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m)) =
          code (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m) := by
        apply Fin.ext
        dsimp only [bitsToIdx, code, HybridAlgBoolCircuit.signature, H]
        have hfun : (fun j : Fin 256 =>
            if j.val < 256 then (AlgebraicFloor.ptX m).val.testBit j.val
            else (AlgebraicFloor.ptY m).val.testBit 0) =
            lsbSig 256 (AlgebraicFloor.ptX m).val := by
          funext j
          simp [j.isLt, lsbSig]
        rw [hfun, ← mod_two_pow_eq_lsbWitness]
        have hxlt : (AlgebraicFloor.ptX m).val < 2 ^ 256 :=
          lt_trans (AlgebraicFloor.ptX m).val_lt Secp256k1.p_bit_bounds.2
        rw [Nat.mod_eq_of_lt hxlt]
        have hnot : ¬ (256 < 256) := by decide
        simp only [hnot, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
        rcases Nat.mod_two_eq_zero_or_one (AlgebraicFloor.ptY m).val with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hidx, hlookup m hm1 hmn]

/-! ### 3B. Heavy-Strip vs. Equidistribution Dichotomy for ANY `k` (Including `k = 150, 200`!) -/

/-- **Heavy-Strip vs. Equidistribution Dichotomy on Any Prime-Order `j = 0` Curve (`n < p`):**
For **ANY `k : ℕ`** (even `k = 150` or `k = 200`!), ANY threshold `M_max : ℕ`, and ANY family of
per-strip degree-`≤ D` rational functions `(P_r, Q_r)` in the stripped quotient coordinate
`(stripQuot (2^k) x, y)` solving ECDLP on every `mod 2^k` strip:
**EITHER:**
1. Every `mod 2^k` strip holds `≤ M_max` curve points (`∀ r₀, (j0LSBStrip G n k r₀).card ≤ M_max`),
**OR:**
2. There exists a heavy strip `r₀ < 2 ^ k` with `M_max < (j0LSBStrip G n k r₀).card`, which
   **ALONE** forces:
   * `M_max * (M_max + 1) ≤ 2 * (n - 1) * (6 * D + 2)` (hence `M_max ^ 2 ≤ 2 * (n - 1) * (6 * D + 2)`),
   * **`M_max ^ 2 / (12 * n) ≤ D`**, AND
   * **`4 * n ≤ M_max ^ 2 → (M_max ^ 2 - 4 * n) / (12 * n) < D`** (strict!)! -/
theorem j0_heavy_strip_vs_equidistribution_dichotomy {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_lt_p : n < p)
    (k M_max D : ℕ)
    (P Q : ℕ → MvPolynomial (Fin 2) (ZMod p))
    (hdeg : ∀ r₀ < 2 ^ k, max (P r₀).totalDegree (Q r₀).totalDegree ≤ D)
    (hmatch : ∀ m : ℕ, 1 ≤ m → m < n →
      let r₀ := (j0PtX G m).val % 2 ^ k
      MvPolynomial.eval ![stripQuot (2 ^ k) (j0PtX G m), j0PtY G m] (Q r₀) ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ k) (j0PtX G m), j0PtY G m] (P r₀) /
        MvPolynomial.eval ![stripQuot (2 ^ k) (j0PtX G m), j0PtY G m] (Q r₀) = (m : ZMod p)) :
    (∀ r₀ : ℕ, (j0LSBStrip G n k r₀).card ≤ M_max) ∨
    (∃ r₀ < 2 ^ k,
      M_max < (j0LSBStrip G n k r₀).card ∧
      M_max * (M_max + 1) ≤ 2 * (n - 1) * (6 * D + 2) ∧
      M_max ^ 2 ≤ 2 * (n - 1) * (6 * D + 2) ∧
      M_max ^ 2 / (12 * n) ≤ D ∧
      (4 * n ≤ M_max ^ 2 → (M_max ^ 2 - 4 * n) / (12 * n) < D)) := by
  classical
  by_cases hall : ∀ r₀ : ℕ, (j0LSBStrip G n k r₀).card ≤ M_max
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨r₀, hr₀_heavy⟩ := hall
    have hne : (j0LSBStrip G n k r₀).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m₀, hm₀⟩ := hne
    have hr₀_eq : (j0PtX G m₀).val % 2 ^ k = r₀ := (Finset.mem_filter.mp hm₀).2
    have hr₀_lt : r₀ < 2 ^ k := by rw [← hr₀_eq]; exact Nat.mod_lt _ (by positivity)
    have hlw := (j0_single_lsb_strip_rat_bound_sharp hp5 hb hn_prime hn3 hord
      (ne_of_lt hn_lt_p) (by omega) k r₀ (P r₀) (Q r₀) (j0LSBStrip G n k r₀)
      (Finset.Subset.refl _) (fun m hm => by
        have hmf := Finset.mem_filter.mp hm
        have hmi := Finset.mem_Icc.mp hmf.1
        have h := hmatch m hmi.1 (by omega)
        dsimp only at h
        rwa [hmf.2] at h)).2 hn_lt_p
    have hdeg_r := hdeg r₀ hr₀_lt
    have hlwD : (j0LSBStrip G n k r₀).card * ((j0LSBStrip G n k r₀).card - 1) ≤
        2 * (n - 1) * (6 * D + 2) :=
      le_trans hlw (Nat.mul_le_mul_left _ (by omega))
    have hM1 : M_max * (M_max + 1) ≤ 2 * (n - 1) * (6 * D + 2) := by
      calc M_max * (M_max + 1)
          = (M_max + 1) * M_max := mul_comm _ _
        _ ≤ (j0LSBStrip G n k r₀).card * ((j0LSBStrip G n k r₀).card - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2 * (n - 1) * (6 * D + 2) := hlwD
    have hM2 : M_max ^ 2 ≤ 2 * (n - 1) * (6 * D + 2) := by
      calc M_max ^ 2 = M_max * M_max := sq M_max
        _ ≤ M_max * (M_max + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ ≤ 2 * (n - 1) * (6 * D + 2) := hM1
    have hlt_12n : M_max ^ 2 < 12 * n * D + 4 * n := by
      have hexp : 2 * (n - 1) * (6 * D + 2) = 12 * (n - 1) * D + 4 * (n - 1) := by ring
      have h1 : 12 * (n - 1) * D ≤ 12 * n * D := by gcongr; omega
      have h2 : 4 * (n - 1) < 4 * n := by omega
      omega
    have hdiv_le : M_max ^ 2 / (12 * n) ≤ D := by
      have hq : 12 * n * (M_max ^ 2 / (12 * n)) ≤ M_max ^ 2 := Nat.mul_div_le _ _
      have hlt_succ : 12 * n * (M_max ^ 2 / (12 * n)) < 12 * n * (D + 1) := by
        have h4 : 12 * n * D + 4 * n < 12 * n * (D + 1) := by
          have : 12 * n * (D + 1) = 12 * n * D + 12 * n := by ring
          omega
        omega
      have hlt' : M_max ^ 2 / (12 * n) < D + 1 := Nat.lt_of_mul_lt_mul_left hlt_succ
      omega
    have hstrict : 4 * n ≤ M_max ^ 2 → (M_max ^ 2 - 4 * n) / (12 * n) < D := by
      intro h4n
      have hq : 12 * n * ((M_max ^ 2 - 4 * n) / (12 * n)) ≤ M_max ^ 2 - 4 * n := Nat.mul_div_le _ _
      have hlt_mul : 12 * n * ((M_max ^ 2 - 4 * n) / (12 * n)) < 12 * n * D := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
    exact ⟨r₀, hr₀_lt, hr₀_heavy, hM1, hM2, hdiv_le, hstrict⟩

/-- **Bitcoin `secp256k1` Heavy-Strip vs. Equidistribution Dichotomy (ANY `k`, e.g. `k = 150, 200`!):**
For ANY `k : ℕ` (way past `k = 128`!) and ANY power-of-two threshold `2 ^ s` (`s ≥ 130`):
EITHER every `mod 2 ^ k` `LSB` strip holds `≤ 2 ^ s` points, OR the heaviest strip ALONE forces
**`2 ^ (2 * s - 260) < D`**! -/
theorem secp256k1_heavy_strip_vs_equidistribution_dichotomy (k s D : ℕ) (hs : 130 ≤ s)
    (P Q : ℕ → MvPolynomial (Fin 2) (ZMod Secp256k1.p))
    (hdeg : ∀ r₀ < 2 ^ k, max (P r₀).totalDegree (Q r₀).totalDegree ≤ D)
    (hmatch : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      let r₀ := (AlgebraicFloor.ptX m).val % 2 ^ k
      MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (P r₀) /
        MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) =
        (m : ZMod Secp256k1.p)) :
    (∀ r₀ : ℕ, ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
      (AlgebraicFloor.ptX m).val % 2 ^ k = r₀).card ≤ 2 ^ s) ∨
    2 ^ (2 * s - 260) < D := by
  have hmatch' : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      let r₀ := (j0PtX (b := 7) Secp256k1.G m).val % 2 ^ k
      MvPolynomial.eval ![stripQuot (2 ^ k) (j0PtX (b := 7) Secp256k1.G m),
        j0PtY (b := 7) Secp256k1.G m] (Q r₀) ≠ 0 ∧
      MvPolynomial.eval ![stripQuot (2 ^ k) (j0PtX (b := 7) Secp256k1.G m),
        j0PtY (b := 7) Secp256k1.G m] (P r₀) /
      MvPolynomial.eval ![stripQuot (2 ^ k) (j0PtX (b := 7) Secp256k1.G m),
        j0PtY (b := 7) Secp256k1.G m] (Q r₀) = (m : ZMod Secp256k1.p) := by
    intro m hm1 hmn
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    dsimp only
    rw [hx, hy]
    exact hmatch m hm1 hmn
  rcases j0_heavy_strip_vs_equidistribution_dichotomy (p := Secp256k1.p) (n := Secp256k1.n)
      (b := 7) (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
      secp256k1_addOrderOf_G (by decide) k (2 ^ s) D P Q hdeg hmatch' with hall | ⟨_, _, _, _, hM2, _, _⟩
  · left
    intro r₀
    have heq : ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
        (AlgebraicFloor.ptX m).val % 2 ^ k = r₀) =
        j0LSBStrip (b := 7) Secp256k1.G Secp256k1.n k r₀ := by
      ext m
      simp only [j0LSBStrip, j0ModStrip, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, hmn⟩, hrem⟩
        rcases secp256k1_j0Pt_eq_pt hm1 (by omega) with ⟨hx, _⟩
        exact ⟨⟨hm1, hmn⟩, by rw [hx]; exact hrem⟩
      · rintro ⟨⟨hm1, hmn⟩, hrem⟩
        rcases secp256k1_j0Pt_eq_pt hm1 (by omega) with ⟨hx, _⟩
        exact ⟨⟨hm1, hmn⟩, by rw [← hx]; exact hrem⟩
    rw [heq]
    exact hall r₀
  · right
    by_contra hle; push Not at hle
    have hn_lt : Secp256k1.n - 1 < 2 ^ 256 := by decide
    have hpow_s : (2 ^ s) ^ 2 = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm]
    have h260 : 2 ^ (2 * s) = 2 ^ 260 * 2 ^ (2 * s - 260) := by
      rw [← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    have h1 : 2 * (Secp256k1.n - 1) * (6 * D + 2) <
        2 * 2 ^ 256 * (6 * 2 ^ (2 * s - 260) + 2) := by
      have hposD : 0 < 6 * D + 2 := by omega
      have hlt1 : 2 * (Secp256k1.n - 1) * (6 * D + 2) < 2 * 2 ^ 256 * (6 * D + 2) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hposD
      have hle2 : 2 * 2 ^ 256 * (6 * D + 2) ≤ 2 * 2 ^ 256 * (6 * 2 ^ (2 * s - 260) + 2) := by
        gcongr
      omega
    have h2 : 2 * 2 ^ 256 * (6 * 2 ^ (2 * s - 260) + 2) ≤ 2 ^ 260 * 2 ^ (2 * s - 260) := by
      have hpos : 1 ≤ 2 ^ (2 * s - 260) := Nat.one_le_pow _ _ (by decide)
      have h16 : 2 ^ 260 = 16 * 2 ^ 256 := by norm_num
      rw [h16]
      have hexp : 2 * 2 ^ 256 * (6 * 2 ^ (2 * s - 260) + 2) =
          12 * 2 ^ 256 * 2 ^ (2 * s - 260) + 4 * 2 ^ 256 := by ring
      have hrhs : 16 * 2 ^ 256 * 2 ^ (2 * s - 260) =
          12 * 2 ^ 256 * 2 ^ (2 * s - 260) + 4 * 2 ^ 256 * 2 ^ (2 * s - 260) := by ring
      have hge1 : 4 * 2 ^ 256 ≤ 4 * 2 ^ 256 * 2 ^ (2 * s - 260) := by
        calc 4 * 2 ^ 256 = 4 * 2 ^ 256 * 1 := (mul_one _).symm
          _ ≤ 4 * 2 ^ 256 * 2 ^ (2 * s - 260) := Nat.mul_le_mul_left _ hpos
      omega
    omega

/-- Concrete `k = 150` and `k = 200` heavy-strip vs. equidistribution milestones on `secp256k1`:
* At `k = 150`: EITHER every `mod 2^{150}` strip holds `≤ 2^{140}` curve points, OR `2 ^ 20 < D`;
* At `k = 200`: EITHER every `mod 2^{200}` strip holds `≤ 2^{160}` curve points, OR `2 ^ 60 < D`! -/
theorem secp256k1_k150_k200_heavy_strip_dichotomy :
    (∀ (D : ℕ) (P Q : ℕ → MvPolynomial (Fin 2) (ZMod Secp256k1.p)),
      (∀ r₀ < 2 ^ 150, max (P r₀).totalDegree (Q r₀).totalDegree ≤ D) →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        let r₀ := (AlgebraicFloor.ptX m).val % 2 ^ 150
        MvPolynomial.eval ![stripQuot (2 ^ 150) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) ≠ 0 ∧
        MvPolynomial.eval ![stripQuot (2 ^ 150) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (P r₀) /
          MvPolynomial.eval ![stripQuot (2 ^ 150) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) =
          (m : ZMod Secp256k1.p)) →
      (∀ r₀ : ℕ, ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
        (AlgebraicFloor.ptX m).val % 2 ^ 150 = r₀).card ≤ 2 ^ 140) ∨
      2 ^ 20 < D) ∧
    (∀ (D : ℕ) (P Q : ℕ → MvPolynomial (Fin 2) (ZMod Secp256k1.p)),
      (∀ r₀ < 2 ^ 200, max (P r₀).totalDegree (Q r₀).totalDegree ≤ D) →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        let r₀ := (AlgebraicFloor.ptX m).val % 2 ^ 200
        MvPolynomial.eval ![stripQuot (2 ^ 200) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) ≠ 0 ∧
        MvPolynomial.eval ![stripQuot (2 ^ 200) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (P r₀) /
          MvPolynomial.eval ![stripQuot (2 ^ 200) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) =
          (m : ZMod Secp256k1.p)) →
      (∀ r₀ : ℕ, ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
        (AlgebraicFloor.ptX m).val % 2 ^ 200 = r₀).card ≤ 2 ^ 160) ∨
      2 ^ 60 < D) :=
  ⟨fun D P Q hdeg hmatch =>
      secp256k1_heavy_strip_vs_equidistribution_dichotomy 150 140 D (by decide) P Q hdeg hmatch,
    fun D P Q hdeg hmatch =>
      secp256k1_heavy_strip_vs_equidistribution_dichotomy 200 160 D (by decide) P Q hdeg hmatch⟩

/-! ### 3C. Exact `k = 128` Single-Strip Wall & Cross-Strip Necessity (Honest Diagnosis of Missing Lemma #1) -/

/-- Exact real single-strip Lange–Winterhof shift-collision ratio:
`ρ_LW(n, M_r) := M_r (M_r - 1) / (2 (n - 1))`.
The single-strip Lange–Winterhof theorem forces `ρ_LW(n, M_r) ≤ 6 D + 2`; once `ρ_LW < 1`
(a fortiori `≤ 1 / 2`), even `D = 0` vacuously satisfies the single-strip inequality! -/
noncomputable def lwSingleStripRatio (n M_r : ℕ) : ℝ :=
  ((M_r * (M_r - 1) : ℕ) : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))

/-- **General Single-Strip Collision Vacuity Lemma (`single_strip_lw_ratio_wall_general`):**
Whenever `2 ≤ n` and `M_r * (M_r - 1) ≤ n - 1`:
1. `lwSingleStripRatio n M_r ≤ 1 / 2` (hence `< 1`), AND
2. `M_r * (M_r - 1) ≤ 2 * (n - 1) * (6 * 0 + 2)` holds vacuously at **`D = 0`**! -/
theorem single_strip_lw_ratio_wall_general {n M_r : ℕ} (hn : 2 ≤ n)
    (hM : M_r * (M_r - 1) ≤ n - 1) :
    lwSingleStripRatio n M_r ≤ 1 / 2 ∧
    lwSingleStripRatio n M_r < 1 ∧
    M_r * (M_r - 1) ≤ 2 * (n - 1) * (6 * 0 + 2) := by
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by positivity
  have hle_half : lwSingleStripRatio n M_r ≤ 1 / 2 := by
    unfold lwSingleStripRatio
    rw [div_le_iff₀ hden_pos]
    have hcast : ((M_r * (M_r - 1) : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hM
    linarith
  exact ⟨hle_half, by linarith, by omega⟩

/-- **Exact `k = 128` Single-Strip Wall on Bitcoin's `secp256k1` (`secp256k1_k128_single_strip_wall`):**
Mathematically certifies the exact wall at `k = 128` (`2^k ≥ n / 2^{128}`):
1. For EVERY `k ≥ 128`, `Secp256k1.n ≤ 2 ^ k * 2 ^ 128`, `Secp256k1.n / 2 ^ 128 ≤ 2 ^ k`, and the
   exact balanced ceiling strip size satisfies `(Secp256k1.n - 1) / 2 ^ k + 1 ≤ 2 ^ 128 - 1`.
2. For EVERY balanced strip `M_r ≤ 2 ^ 128 - 1`, the Lange–Winterhof ratio drops strictly below
   **`1 / 2`** (`lwSingleStripRatio Secp256k1.n M_r < 1 / 2 < 1`), and `D = 0` vacuously satisfies
   `M_r * (M_r - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * 0 + 2)`!
3. Even at the ceiling `M_r ≤ 2 ^ 128`, `lwSingleStripRatio Secp256k1.n M_r < 1` (in fact `< 501 / 1000`),
   the integer average `(M_r * (M_r - 1)) / (2 * (Secp256k1.n - 1)) = 0`, and `D = 0` vacuously
   satisfies the single-strip inequality!
4. For ANY partition of `{1, ..., Secp256k1.n - 1}` whose strips/regions all have size `≤ 2 ^ 128`
   (possible whenever `B ≥ 2 ^ 128`!), **NO single strip** breaks `ρ_LW < 1` or rules out `D = 0`! -/
theorem secp256k1_k128_single_strip_wall :
    (∀ k : ℕ, 128 ≤ k →
      Secp256k1.n ≤ 2 ^ k * 2 ^ 128 ∧
      Secp256k1.n / 2 ^ 128 ≤ 2 ^ k ∧
      (Secp256k1.n - 1) / 2 ^ k + 1 ≤ 2 ^ 128 - 1) ∧
    (∀ M_r : ℕ, M_r ≤ 2 ^ 128 - 1 →
      lwSingleStripRatio Secp256k1.n M_r < 1 / 2 ∧
      lwSingleStripRatio Secp256k1.n M_r < 1 ∧
      M_r * (M_r - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * 0 + 2)) ∧
    (∀ M_r : ℕ, M_r ≤ 2 ^ 128 →
      lwSingleStripRatio Secp256k1.n M_r < 501 / 1000 ∧
      lwSingleStripRatio Secp256k1.n M_r < 1 ∧
      (M_r * (M_r - 1)) / (2 * (Secp256k1.n - 1)) = 0 ∧
      M_r * (M_r - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * 0 + 2)) ∧
    (∀ {ι : Type*} [DecidableEq ι] (sig : ℕ → ι),
      (∀ r : ι, ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m => sig m = r).card ≤ 2 ^ 128) →
      ∀ r : ι,
        let M_r := ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m => sig m = r).card
        lwSingleStripRatio Secp256k1.n M_r < 1 ∧
        M_r * (M_r - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * 0 + 2)) := by
  have hnm1_pos : (0 : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by decide)
  have hden_pos : (0 : ℝ) < 2 * ((Secp256k1.n - 1 : ℕ) : ℝ) := by positivity
  have h128_ceil : ∀ M_r : ℕ, M_r ≤ 2 ^ 128 →
      lwSingleStripRatio Secp256k1.n M_r < 501 / 1000 ∧
      lwSingleStripRatio Secp256k1.n M_r < 1 ∧
      (M_r * (M_r - 1)) / (2 * (Secp256k1.n - 1)) = 0 ∧
      M_r * (M_r - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * 0 + 2) := by
    intro M_r hM
    have hmul : M_r * (M_r - 1) ≤ 2 ^ 128 * (2 ^ 128 - 1) :=
      Nat.mul_le_mul hM (Nat.sub_le_sub_right hM 1)
    have hnum_lt : 1000 * (2 ^ 128 * (2 ^ 128 - 1)) < 501 * (2 * (Secp256k1.n - 1)) := by decide
    have hlt_2n : M_r * (M_r - 1) < 2 * (Secp256k1.n - 1) := by omega
    have hlt_501 : lwSingleStripRatio Secp256k1.n M_r < 501 / 1000 := by
      unfold lwSingleStripRatio
      rw [div_lt_iff₀ hden_pos]
      have hcast : ((1000 * (M_r * (M_r - 1)) : ℕ) : ℝ) <
          ((501 * (2 * (Secp256k1.n - 1)) : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      push_cast at hcast ⊢
      linarith
    exact ⟨hlt_501, by linarith, Nat.div_eq_of_lt hlt_2n, by omega⟩
  refine ⟨?_, ?_, h128_ceil, fun sig hbal r => ⟨(h128_ceil _ (hbal r)).2.1, (h128_ceil _ (hbal r)).2.2.2⟩⟩
  · intro k hk
    have hpow : 2 ^ 128 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hn_le128 : Secp256k1.n ≤ 2 ^ 128 * 2 ^ 128 := by decide
    have hdiv128 : Secp256k1.n / 2 ^ 128 ≤ 2 ^ 128 := by decide
    have havg128 : (Secp256k1.n - 1) / 2 ^ 128 + 1 ≤ 2 ^ 128 - 1 := by decide
    have hdiv_mono : (Secp256k1.n - 1) / 2 ^ k ≤ (Secp256k1.n - 1) / 2 ^ 128 :=
      Nat.div_le_div_left hpow (by decide)
    exact ⟨le_trans hn_le128 (Nat.mul_le_mul_right _ hpow), le_trans hdiv128 hpow, by omega⟩
  · intro M_r hM
    have hmul : M_r * (M_r - 1) ≤ (2 ^ 128 - 1) * (2 ^ 128 - 2) :=
      Nat.mul_le_mul hM (Nat.sub_le_sub_right hM 1)
    have hlt_nm1 : (2 ^ 128 - 1) * (2 ^ 128 - 2) < Secp256k1.n - 1 := by decide
    have hlt_half : lwSingleStripRatio Secp256k1.n M_r < 1 / 2 := by
      unfold lwSingleStripRatio
      rw [div_lt_iff₀ hden_pos]
      have hcast : ((M_r * (M_r - 1) : ℕ) : ℝ) < ((Secp256k1.n - 1 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (by omega)
      linarith
    exact ⟨hlt_half, by linarith, by omega⟩

/-- **Exact `k = 192` Single-Strip Wall Across ALL FIVE `secp384k1` Candidates:**
Whenever `M_r ≤ 2 ^ 192`, every candidate in `Secp384k1CurveFloor.allSecp384k1Candidates`
has `lwSingleStripRatio c.n M_r < 1` AND vacuously satisfies `M_r * (M_r - 3) ≤ 2 * (c.n - 1) * (6 * 0 + 2)`
at `D = 0`! -/
theorem secp384k1_k192_single_strip_wall
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    {M_r : ℕ} (hM : M_r ≤ 2 ^ 192) :
    lwSingleStripRatio c.n M_r < 1 ∧
    M_r * (M_r - 3) ≤ 2 * (c.n - 1) * (6 * 0 + 2) := by
  have hparams : 2 ≤ c.n ∧ 2 ^ 192 * (2 ^ 192 - 1) < 2 * (c.n - 1) := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hmul : M_r * (M_r - 1) ≤ 2 ^ 192 * (2 ^ 192 - 1) :=
    Nat.mul_le_mul hM (Nat.sub_le_sub_right hM 1)
  have hlt_2n : M_r * (M_r - 1) < 2 * (c.n - 1) := lt_of_le_of_lt hmul hparams.2
  have hnm1_pos : (0 : ℝ) < ((c.n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < 2 * ((c.n - 1 : ℕ) : ℝ) := by positivity
  have hlt_one : lwSingleStripRatio c.n M_r < 1 := by
    unfold lwSingleStripRatio
    rw [div_lt_iff₀ hden_pos, one_mul]
    have hcast : ((M_r * (M_r - 1) : ℕ) : ℝ) < ((2 * (c.n - 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hlt_2n
    push_cast at hcast ⊢
    linarith
  have hsub3 : M_r * (M_r - 3) ≤ M_r * (M_r - 1) := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hlt_one, by omega⟩

/-- Strictly ordered pairs `(a, b) ∈ Ω × Ω` with `a < b`. -/
def orderedPairs (Ω : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Ω ×ˢ Ω).filter fun ab => ab.1 < ab.2

/-- Same-strip ordered pairs `(a, b)` with `a < b` and `sig a = sig b`. -/
def sameStripPairs {ι : Type*} [DecidableEq ι] (Ω : Finset ℕ) (sig : ℕ → ι) : Finset (ℕ × ℕ) :=
  (orderedPairs Ω).filter fun ab => sig ab.1 = sig ab.2

/-- Cross-strip ordered pairs `(a, b)` with `a < b` and `sig a ≠ sig b`. -/
def crossStripPairs {ι : Type*} [DecidableEq ι] (Ω : Finset ℕ) (sig : ℕ → ι) : Finset (ℕ × ℕ) :=
  (orderedPairs Ω).filter fun ab => sig ab.1 ≠ sig ab.2

theorem two_mul_orderedPairs_card (Ω : Finset ℕ) :
    2 * (orderedPairs Ω).card = Ω.card * (Ω.card - 1) := by
  classical
  induction Ω using Finset.induction with
  | empty => simp [orderedPairs]
  | insert x s hx ih =>
    let A := orderedPairs s
    let B := (s.filter fun b => x < b).image fun b => (x, b)
    let C := (s.filter fun a => a < x).image fun a => (a, x)
    have hdecomp : orderedPairs (insert x s) = A ∪ (B ∪ C) := by
      ext ⟨a, b⟩
      simp only [orderedPairs, A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | ha, rfl | hb⟩, hab⟩
        · exact absurd hab (lt_irrefl _)
        · exact Or.inr (Or.inl ⟨b, ⟨hb, hab⟩, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, ⟨ha, hab⟩, rfl, rfl⟩)
        · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨b', ⟨hb', hxb'⟩, rfl, rfl⟩ | ⟨a', ⟨ha', ha'x⟩, rfl, rfl⟩)
        · exact ⟨⟨Or.inr ha, Or.inr hb⟩, hab⟩
        · exact ⟨⟨Or.inl rfl, Or.inr hb'⟩, hxb'⟩
        · exact ⟨⟨Or.inr ha', Or.inl rfl⟩, ha'x⟩
    have hdisjBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hB hC
      simp only [B, C, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at hB hC
      rcases hB with ⟨b', ⟨_, hxb'⟩, rfl, rfl⟩
      rcases hC with ⟨a', ⟨_, ha'x⟩, rfl, hEq⟩
      omega
    have hdisjA : Disjoint A (B ∪ C) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hA hBC
      simp only [A, B, C, orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq] at hA hBC
      rcases hBC with ⟨b', _, rfl, rfl⟩ | ⟨a', _, rfl, rfl⟩
      · exact hx hA.1.1
      · exact hx hA.1.2
    have hB_card : B.card = (s.filter fun b => x < b).card := by
      apply Finset.card_image_of_injective
      intro b₁ b₂ h; exact (Prod.mk.inj h).2
    have hC_card : C.card = (s.filter fun a => a < x).card := by
      apply Finset.card_image_of_injective
      intro a₁ a₂ h; exact (Prod.mk.inj h).1
    have hBC_sum : (s.filter fun b => x < b).card + (s.filter fun a => a < x).card = s.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext y
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩); exact hy; exact hy
        · intro hy
          have hne : y ≠ x := fun h => hx (h ▸ hy)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨hy, hlt⟩
          · exact Or.inl ⟨hy, hgt⟩
      · rw [Finset.disjoint_left]
        intro y h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
    rw [hdecomp, Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjBC,
      hB_card, hC_card, hBC_sum, Finset.card_insert_of_notMem hx]
    have hmul_sub : s.card * (s.card - 1) + 2 * s.card = (s.card + 1) * s.card := by
      cases hs : s.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    dsimp only [A]
    omega

/-- **Exact Same-Strip vs. Cross-Strip Pair Accounting Theorem (`cross_strip_pairs_accounting`):**
For ANY finite set `Ω : Finset ℕ` and ANY strip/region partition `sig : ℕ → ι`:
1. `(orderedPairs Ω).card = (sameStripPairs Ω sig).card + (crossStripPairs Ω sig).card`;
2. `2 * (sameStripPairs Ω sig).card = ∑ r ∈ Ω.image sig, |strip r| * (|strip r| - 1)`;
3. Whenever EVERY strip has size `≤ M_max`:
   * `2 * (sameStripPairs Ω sig).card ≤ Ω.card * (M_max - 1)`, AND
   * **`Ω.card * (Ω.card - M_max) ≤ 2 * (crossStripPairs Ω sig).card`**! -/
theorem cross_strip_pairs_accounting {ι : Type*} [DecidableEq ι]
    (Ω : Finset ℕ) (sig : ℕ → ι) (M_max : ℕ)
    (hbal : ∀ r ∈ Ω.image sig, (Ω.filter fun a => sig a = r).card ≤ M_max) :
    (orderedPairs Ω).card = (sameStripPairs Ω sig).card + (crossStripPairs Ω sig).card ∧
    2 * (sameStripPairs Ω sig).card =
      ∑ r ∈ Ω.image sig,
        (Ω.filter fun a => sig a = r).card * ((Ω.filter fun a => sig a = r).card - 1) ∧
    2 * (sameStripPairs Ω sig).card ≤ Ω.card * (M_max - 1) ∧
    Ω.card * (Ω.card - M_max) ≤ 2 * (crossStripPairs Ω sig).card := by
  have hsplit : (orderedPairs Ω).card =
      (sameStripPairs Ω sig).card + (crossStripPairs Ω sig).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext ab
      simp only [sameStripPairs, crossStripPairs, Finset.mem_union, Finset.mem_filter]
      by_cases h : sig ab.1 = sig ab.2 <;> simp [h]
    · rw [Finset.disjoint_left]
      intro ab h1 h2
      simp only [sameStripPairs, crossStripPairs, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  have hsame_bi : sameStripPairs Ω sig =
      (Ω.image sig).biUnion fun r => orderedPairs (Ω.filter fun a => sig a = r) := by
    ext ⟨a, b⟩
    simp only [sameStripPairs, orderedPairs, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hsig⟩
      exact ⟨sig a, ⟨a, ha, rfl⟩, ⟨⟨ha, rfl⟩, ⟨hb, hsig.symm⟩⟩, hab⟩
    · rintro ⟨r, _, ⟨⟨ha, hra⟩, ⟨hb, hrb⟩⟩, hab⟩
      exact ⟨⟨⟨ha, hb⟩, hab⟩, hra.trans hrb.symm⟩
  have hsame_sum : 2 * (sameStripPairs Ω sig).card =
      ∑ r ∈ Ω.image sig,
        (Ω.filter fun a => sig a = r).card * ((Ω.filter fun a => sig a = r).card - 1) := by
    rw [hsame_bi, Finset.card_biUnion, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun r _ => two_mul_orderedPairs_card _
    · intro r₁ _ r₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_product] at h1 h2
      exact hne (h1.1.1.2.symm.trans h2.1.1.2)
  have hΩ_sum : Ω.card = ∑ r ∈ Ω.image sig, (Ω.filter fun a => sig a = r).card := by
    have hbi : Ω = (Ω.image sig).biUnion fun r => Ω.filter fun a => sig a = r := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ha => ⟨sig a, ⟨a, ha, rfl⟩, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hsame_le : 2 * (sameStripPairs Ω sig).card ≤ Ω.card * (M_max - 1) := by
    rw [hsame_sum, hΩ_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun r hr =>
      Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hbal r hr) 1)
  have hcross_ge : Ω.card * (Ω.card - M_max) ≤ 2 * (crossStripPairs Ω sig).card := by
    have htot := two_mul_orderedPairs_card Ω
    by_cases hM0 : M_max = 0
    · subst hM0
      have hΩ0 : Ω.card = 0 := by
        rw [hΩ_sum]
        exact Finset.sum_eq_zero fun r hr => Nat.le_zero.mp (hbal r hr)
      rw [hΩ0]; simp
    · by_cases hbig : Ω.card ≤ M_max
      · rw [Nat.sub_eq_zero_of_le hbig, mul_zero]; exact Nat.zero_le _
      · have hident : Ω.card * (Ω.card - M_max) + Ω.card * (M_max - 1) =
            Ω.card * (Ω.card - 1) := by
          have hsub : (Ω.card - M_max) + (M_max - 1) = Ω.card - 1 := by omega
          calc Ω.card * (Ω.card - M_max) + Ω.card * (M_max - 1)
              = Ω.card * ((Ω.card - M_max) + (M_max - 1)) := by ring
            _ = Ω.card * (Ω.card - 1) := by rw [hsub]
        omega
  exact ⟨hsplit, hsame_sum, hsame_le, hcross_ge⟩

/-- **Cross-Strip Necessity Above `k = 128` on Bitcoin's `secp256k1`
(`secp256k1_cross_strip_necessity_above_k128`):**
For ANY partition `sig` of `{1, ..., Secp256k1.n - 1}` whose strips/regions are balanced
(`∀ r, |strip r| ≤ 2 ^ 128`, achievable whenever `k ≥ 128` and `B ≥ 2 ^ 128`):
1. Every individual strip falls strictly below the `1`-collision-per-shift Lange–Winterhof
   threshold (`lwSingleStripRatio Secp256k1.n M_r < 1`) and admits `D = 0`;
2. Same-strip pairs account for strictly **`< 1 / 2 ^ 127`** of ALL ordered shift pairs
   (`2 ^ 127 * (sameStripPairs Ω sig).card < (orderedPairs Ω).card`);
3. Cross-strip pairs carry **`≥ (Secp256k1.n - 1) * (Secp256k1.n - 1 - 2 ^ 128) / 2`**
   (over `1 - 2^{-127}` of all group-law shift relations!) — mathematically proving that crossing
   `k = 128` when `B ≥ 2 ^ 128` distinct formulas are allowed REQUIRES a **cross-strip algebraic
   correlation lemma**! -/
theorem secp256k1_cross_strip_necessity_above_k128 {ι : Type*} [DecidableEq ι]
    (sig : ℕ → ι)
    (hbal : ∀ r : ι, ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m => sig m = r).card ≤ 2 ^ 128) :
    let Ω := Finset.Icc 1 (Secp256k1.n - 1)
    (∀ r : ι, lwSingleStripRatio Secp256k1.n ((Ω.filter fun m => sig m = r).card) < 1) ∧
    2 ^ 127 * (sameStripPairs Ω sig).card < (orderedPairs Ω).card ∧
    (Secp256k1.n - 1) * (Secp256k1.n - 1 - 2 ^ 128) ≤ 2 * (crossStripPairs Ω sig).card := by
  dsimp only
  set Ω := Finset.Icc 1 (Secp256k1.n - 1)
  have hΩ_card : Ω.card = Secp256k1.n - 1 := by rw [Nat.card_Icc]; simp
  have hacc := cross_strip_pairs_accounting Ω sig (2 ^ 128) (fun r _ => hbal r)
  have htot := two_mul_orderedPairs_card Ω
  rw [hΩ_card] at htot hacc
  refine ⟨fun r => (secp256k1_k128_single_strip_wall.2.2.2 sig hbal r).1, ?_, hacc.2.2.2⟩
  have hmul : 2 ^ 127 * (2 * (sameStripPairs Ω sig).card) ≤
      (Secp256k1.n - 1) * (2 ^ 127 * (2 ^ 128 - 1)) := by
    calc 2 ^ 127 * (2 * (sameStripPairs Ω sig).card)
        ≤ 2 ^ 127 * ((Secp256k1.n - 1) * (2 ^ 128 - 1)) := Nat.mul_le_mul_left _ hacc.2.2.1
      _ = (Secp256k1.n - 1) * (2 ^ 127 * (2 ^ 128 - 1)) := by ring
  have hlt_factor : 2 ^ 127 * (2 ^ 128 - 1) < Secp256k1.n - 1 - 1 := by decide
  have hnm1_pos : 0 < Secp256k1.n - 1 := by decide
  have hstrict : (Secp256k1.n - 1) * (2 ^ 127 * (2 ^ 128 - 1)) <
      (Secp256k1.n - 1) * (Secp256k1.n - 1 - 1) :=
    Nat.mul_lt_mul_of_pos_left hlt_factor hnm1_pos
  have hre : 2 ^ 127 * (2 * (sameStripPairs Ω sig).card) =
      2 * (2 ^ 127 * (sameStripPairs Ω sig).card) := by ring
  omega

end Pillar3K128WallAndCrossStrip

/-! ## Section 4 (Pillar 4): Paul's Loophole Test & Unified Capstone (`lsb_strip_bridge_master_theorem`) -/

section Pillar4PaulLoopholeAndCapstone

/-! ### 4A. Anomalous `n = p` Collapse (`B = 1`, `r = 0`, `maxDeg = 1`, `maxDepth = 1`) -/

/-- Explicit `B = 1`, `maxDeg = 1`, `maxDepth = 1` `FullBitRoutedRatCircuit` solving discrete log
on `(ZMod p, +)` and on ANY anomalous curve via its post-isomorphism coordinate `φ(x • G)`. -/
def anomalousFullBitCircuit (p : ℕ) (g : ZMod p) : FullBitRoutedRatCircuit p 1 where
  route := fun _ => ⟨0, by decide⟩
  branch := fun _ => .div .varX (.const g)

theorem anomalousFullBitCircuit_maxDepth (p : ℕ) (g : ZMod p) :
    (anomalousFullBitCircuit p g).maxDepth = 1 := rfl

theorem anomalousFullBitCircuit_maxDeg {p : ℕ} [Fact p.Prime] (g : ZMod p) :
    (anomalousFullBitCircuit p g).maxDeg = 1 := by
  unfold FullBitRoutedRatCircuit.maxDeg
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _
    simp [anomalousFullBitCircuit, RatExpr.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun i : Fin 1 =>
        max ((anomalousFullBitCircuit p g).branch i).toRat.1.totalDegree
          ((anomalousFullBitCircuit p g).branch i).toRat.2.totalDegree)
      (Finset.mem_univ ⟨0, by decide⟩))
    simp [anomalousFullBitCircuit, RatExpr.toRat]

theorem anomalousFullBitCircuit_evalOpt {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : g ≠ 0)
    (x y : ZMod p) :
    (anomalousFullBitCircuit p g).evalOpt x y = some (x * g⁻¹) := by
  simp [FullBitRoutedRatCircuit.evalOpt, anomalousFullBitCircuit, RatExpr.evalOpt, hg,
    div_eq_mul_inv]

/-- Explicit `B = 1`, `maxDeg = 1`, `maxDepth = 1` two-input `FullBitRoutedRatCircuit` computing
`X / Y` for Smart's non-split `ℤ/p²ℤ` one-clock lift. -/
def smartFullBitCircuit (p : ℕ) : FullBitRoutedRatCircuit p 1 where
  route := fun _ => ⟨0, by decide⟩
  branch := fun _ => .div .varX .varY

theorem smartFullBitCircuit_maxDepth (p : ℕ) : (smartFullBitCircuit p).maxDepth = 1 := rfl

theorem smartFullBitCircuit_maxDeg {p : ℕ} [Fact p.Prime] :
    (smartFullBitCircuit p).maxDeg = 1 := by
  unfold FullBitRoutedRatCircuit.maxDeg
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _
    simp [smartFullBitCircuit, RatExpr.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun i : Fin 1 =>
        max ((smartFullBitCircuit p).branch i).toRat.1.totalDegree
          ((smartFullBitCircuit p).branch i).toRat.2.totalDegree)
      (Finset.mem_univ ⟨0, by decide⟩))
    simp [smartFullBitCircuit, RatExpr.toRat]

theorem smartFullBitCircuit_evalOpt {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hy : y ≠ 0) :
    (smartFullBitCircuit p).evalOpt x y = some (x * y⁻¹) := by
  simp [FullBitRoutedRatCircuit.evalOpt, smartFullBitCircuit, RatExpr.evalOpt, hy, div_eq_mul_inv]

/-- Zero-bit (`r_x = 0, r_y = 0, k = 0`), `maxDepth = 1`, `maxDeg = 1` `LowBitOracleExprCircuit`
solving anomalous `n = p` discrete log (at the post-isomorphism coordinate `φ(x • G)`). -/
def anomalousLowBitExprCircuit (p : ℕ) (g : ZMod p) : LowBitOracleExprCircuit p 0 0 0 where
  cuts := Fin.elim0
  branch := fun _ => .div .varX (.const g)

theorem anomalousLowBitExprCircuit_maxDepth (p : ℕ) (g : ZMod p) :
    (anomalousLowBitExprCircuit p g).maxDepth = 1 := by
  unfold LowBitOracleExprCircuit.maxDepth
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [anomalousLowBitExprCircuit, RatExpr.depth]
  · exact Finset.le_sup
      (f := fun b : Fin 0 → Bool => ((anomalousLowBitExprCircuit p g).branch b).depth)
      (Finset.mem_univ Fin.elim0)

theorem anomalousLowBitExprCircuit_maxDeg {p : ℕ} [Fact p.Prime] (g : ZMod p) :
    (anomalousLowBitExprCircuit p g).toPolyCircuit.maxDeg = 1 := by
  unfold LowBitOracleCircuit.maxDeg LowBitOracleExprCircuit.toPolyCircuit
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [anomalousLowBitExprCircuit, RatExpr.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun b : Fin 0 → Bool =>
        max ((anomalousLowBitExprCircuit p g).branch b).toRat.1.totalDegree
          ((anomalousLowBitExprCircuit p g).branch b).toRat.2.totalDegree)
      (Finset.mem_univ Fin.elim0))
    simp [anomalousLowBitExprCircuit, RatExpr.toRat]

theorem anomalousLowBitExprCircuit_evalStripOpt {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : g ≠ 0)
    (x y : ZMod p) :
    (anomalousLowBitExprCircuit p g).evalStripOpt x y = some (x * g⁻¹) := by
  simp [LowBitOracleExprCircuit.evalStripOpt, anomalousLowBitExprCircuit, RatExpr.evalOpt, hg,
    div_eq_mul_inv]

/-! ### 4B. Smooth `#E = 6` Collapse (`WeakCurveEdge.smoothCurve5`, Raw Affine `(x, y)`) -/

/-- Explicit **`B = 5`, `maxDeg = 0`, `maxDepth = 0`** `FullBitRoutedRatCircuit 5 5` solving exact
ECDLP on smooth `#E = 6` (`WeakCurveEdge.smoothCurve5`) on **raw affine `(x, y)`**! -/
def smoothCurve5FullBitCircuit : FullBitRoutedRatCircuit 5 5 where
  route := fun xy => ⟨xy.2.val, xy.2.val_lt⟩
  branch := fun i =>
    match i.val with
    | 0 => .const 3
    | 1 => .const 1
    | 2 => .const 4
    | 3 => .const 2
    | _ => .const 5

theorem smoothCurve5FullBitCircuit_maxDepth : smoothCurve5FullBitCircuit.maxDepth = 0 := by
  decide

theorem smoothCurve5FullBitCircuit_maxDeg : smoothCurve5FullBitCircuit.maxDeg = 0 := by
  apply Nat.le_zero.mp
  unfold FullBitRoutedRatCircuit.maxDeg
  rw [Finset.sup_le_iff]
  intro i _
  fin_cases i <;> simp [smoothCurve5FullBitCircuit, RatExpr.toRat]

/-- Explicit **`r = 3` low bits (`r_x = 2, r_y = 1`, `k = 3`), `maxDeg = 0`, `maxDepth = 0`**
`LowBitOracleExprCircuit` solving exact ECDLP on smooth `#E = 6` (`WeakCurveEdge.smoothCurve5`)
on **raw affine `(x, y)`** using ONLY the 2 `LSB` bits of `x` and 1 `LSB` parity bit of `y`! -/
def smoothCurve5LSBStripCircuit : LowBitOracleExprCircuit 5 2 1 3 where
  cuts := fun j bits =>
    match j with
    | ⟨0, _⟩ => bits.1 ⟨0, by decide⟩
    | ⟨1, _⟩ => bits.1 ⟨1, by decide⟩
    | ⟨2, _⟩ => bits.2 ⟨0, by decide⟩
  branch := fun s =>
    match s ⟨0, by decide⟩, s ⟨1, by decide⟩, s ⟨2, by decide⟩ with
    | false, false, true => .const 1
    | true, true, true => .const 2
    | false, true, false => .const 3
    | true, true, false => .const 4
    | _, _, _ => .const 5

theorem smoothCurve5LSBStripCircuit_maxDepth : smoothCurve5LSBStripCircuit.maxDepth = 0 := by
  apply Nat.le_zero.mp
  unfold LowBitOracleExprCircuit.maxDepth
  rw [Finset.sup_le_iff]
  intro s _
  dsimp only [smoothCurve5LSBStripCircuit]
  cases s ⟨0, by decide⟩ <;> cases s ⟨1, by decide⟩ <;> cases s ⟨2, by decide⟩ <;> rfl

theorem smoothCurve5LSBStripCircuit_maxDeg :
    smoothCurve5LSBStripCircuit.toPolyCircuit.maxDeg = 0 := by
  apply Nat.le_zero.mp
  unfold LowBitOracleCircuit.maxDeg LowBitOracleExprCircuit.toPolyCircuit
  rw [Finset.sup_le_iff]
  intro s _
  dsimp only [smoothCurve5LSBStripCircuit]
  cases s ⟨0, by decide⟩ <;> cases s ⟨1, by decide⟩ <;> cases s ⟨2, by decide⟩ <;>
    simp [RatExpr.toRat]

private theorem smooth5_crt_eval_local (x y : ZMod 5) (b0 b1 b2 : Bool)
    (h0 : smoothCurve5CRTCircuit.signature x y ⟨0, by decide⟩ = b0)
    (h1 : smoothCurve5CRTCircuit.signature x y ⟨1, by decide⟩ = b1)
    (h2 : smoothCurve5CRTCircuit.signature x y ⟨2, by decide⟩ = b2) :
    smoothCurve5CRTCircuit.evalOpt x y =
      some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        (if b0 then (1 : ZMod 2) else 0,
         if b1 then (1 : ZMod 3) else if b2 then 2 else 0)).val : ZMod 5) := by
  rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
  refine ⟨by simp [smoothCurve5CRTCircuit], ?_⟩
  change MvPolynomial.eval ![x, y]
      (MvPolynomial.C (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        (if smoothCurve5CRTCircuit.signature x y ⟨0, by decide⟩ then (1 : ZMod 2) else 0,
         if smoothCurve5CRTCircuit.signature x y ⟨1, by decide⟩ then (1 : ZMod 3)
         else if smoothCurve5CRTCircuit.signature x y ⟨2, by decide⟩ then 2 else 0)).val : ZMod 5)) /
      MvPolynomial.eval ![x, y] 1 = _
  rw [map_one, div_one, MvPolynomial.eval_C, h0, h1, h2]

/-- **Paul's Loophole Test for `FullBitRoutedRatCircuit` & `LowBitOracleExprCircuit`
(`lsb_strip_bridge_paul_loophole_test`):**
Verifies that our exact Wave 21 `LSB`-strip and full-bit-router models collapse cleanly when
non-anomalous prime order (`n ≠ p`, `Nat.Prime n`) is dropped:
1. **Anomalous `n = p` Collapse (`B = 1`, `r = 0`, `maxDeg = 1`, `maxDepth = 1`):**
   * Universal `(ZMod p, +)`, Smart's non-split `ℤ/p²ℤ` lift `oneClockNonSplitExt hp`, and concrete
     anomalous `WeakCurveEdge.anomCurve5` (`#E(𝔽_5) = 5 = p`, transparently noting the
     post-isomorphism additive coordinate `anomCurve5Iso (x • anomG5)` / `smartExtract ext`) all
     collapse in BOTH `FullBitRoutedRatCircuit p 1` AND `LowBitOracleExprCircuit p 0 0 0`!
2. **Smooth `#E = 6` Collapse (`WeakCurveEdge.smoothCurve5`, Raw Affine `(x, y)`):**
   * `smoothCurve5FullBitCircuit : FullBitRoutedRatCircuit 5 5` (`B = 5`, `maxDeg = 0`, `maxDepth = 0`)
     AND `smoothCurve5LSBStripCircuit : LowBitOracleExprCircuit 5 2 1 3` (`r = 2 + 1 = 3` low
     bits, `maxDeg = 0`, `maxDepth = 0`) BOTH solve exact ECDLP on raw affine `(x, y)`! -/
theorem lsb_strip_bridge_paul_loophole_test :
    -- (1) Anomalous n = p collapse: B = 1 / r = 0, maxDeg = 1, maxDepth = 1 (post-iso coord)
    ((∀ {p : ℕ} [hp : Fact p.Prime],
        let ext := PadicTwoClockFloor.oneClockNonSplitExt hp.out
        ¬ ext.Splits ∧
        (smartFullBitCircuit p).maxDeg = 1 ∧
        (smartFullBitCircuit p).maxDepth = 1 ∧
        ∀ (gLift : ZMod (p ^ 2)), ext.π gLift ≠ 0 →
          ∀ (k : ZMod p) (pLift : ZMod (p ^ 2)),
            ext.π pLift = k • ext.π gLift →
              (smartFullBitCircuit p).evalOpt
                (PadicTwoClockFloor.smartExtract ext pLift)
                (PadicTwoClockFloor.smartExtract ext gLift) = some k) ∧
      (let g5 := WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5;
        WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
        Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
        (anomalousFullBitCircuit 5 g5).maxDeg = 1 ∧
        (anomalousFullBitCircuit 5 g5).maxDepth = 1 ∧
        (anomalousLowBitExprCircuit 5 g5).toPolyCircuit.maxDeg = 1 ∧
        (anomalousLowBitExprCircuit 5 g5).maxDepth = 1 ∧
        ∀ (x : ℕ) (y : ZMod 5),
          (anomalousFullBitCircuit 5 g5).evalOpt
            (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5) ∧
          (anomalousLowBitExprCircuit 5 g5).evalStripOpt
            (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5))) ∧
    -- (2) Smooth #E = 6 collapse on raw affine (x, y): B = 5 AND r = 3 low bits, deg = 0, depth = 0
    (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
      smoothCurve5FullBitCircuit.maxDeg = 0 ∧
      smoothCurve5FullBitCircuit.maxDepth = 0 ∧
      smoothCurve5LSBStripCircuit.toPolyCircuit.maxDeg = 0 ∧
      smoothCurve5LSBStripCircuit.maxDepth = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < 6 →
        ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
          m • WeakCurveEdge.smoothG5 = .some x y hns ∧
          smoothCurve5FullBitCircuit.evalOpt x y = some (m : ZMod 5) ∧
          smoothCurve5LSBStripCircuit.evalOpt x y = some (m : ZMod 5) ∧
          smoothCurve5LSBStripCircuit.evalStripOpt x y = some (m : ZMod 5)) := by
  rcases anomalous_zero_cut_degree_one_collapse with
    ⟨_, _, hsmart, ⟨hΔ, hcard, _, _, _, _⟩⟩
  rcases smooth_order_few_cuts_contrast with ⟨_, hscard, _, _, _, hseval⟩
  refine ⟨⟨fun {p} hp => ?_, ?_⟩, ?_⟩
  · have h3 := @hsmart p hp
    refine ⟨h3.1, smartFullBitCircuit_maxDeg, smartFullBitCircuit_maxDepth p, ?_⟩
    intro gLift hG k pLift hP
    have hne : PadicTwoClockFloor.smartExtract
        (PadicTwoClockFloor.oneClockNonSplitExt hp.out) gLift ≠ 0 := by
      rw [PadicTwoClockFloor.smartExtract_oneClockNonSplitExt hp.out gLift]
      exact hG
    have hrec := (PadicTwoClockFloor.padic_two_clock_dichotomy.{0} hp.out).1.2 gLift hG k pLift hP
    rw [smartFullBitCircuit_evalOpt _ _ hne, hrec]
  · have hw := WeakCurveEdge.weak_anomalous_curve_witness
    have hφG : WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5 ≠ 0 :=
      (WeakCurveEdge.anomalous_group_dlog_via_iso WeakCurveEdge.anomCurve5Iso
        WeakCurveEdge.anomG5 WeakCurveEdge.anomG5_ne_zero 0 0 (by simp)).1
    refine ⟨hΔ, hcard, anomalousFullBitCircuit_maxDeg _, anomalousFullBitCircuit_maxDepth _ _,
      anomalousLowBitExprCircuit_maxDeg _, anomalousLowBitExprCircuit_maxDepth _ _, fun x y => ?_⟩
    exact ⟨by rw [anomalousFullBitCircuit_evalOpt _ hφG, hw.2.2.2 x],
      by rw [anomalousLowBitExprCircuit_evalStripOpt _ hφG, hw.2.2.2 x]⟩
  · refine ⟨hscard, smoothCurve5FullBitCircuit_maxDeg, smoothCurve5FullBitCircuit_maxDepth,
      smoothCurve5LSBStripCircuit_maxDeg, smoothCurve5LSBStripCircuit_maxDepth, ?_⟩
    intro m hm1 hm6
    obtain ⟨x, y, hns, hpt, hev⟩ := hseval m hm1 hm6
    refine ⟨x, y, hns, hpt, ?_⟩
    have hcurve : y ^ 2 = x ^ 3 + 7 := (WeakCurveEdge.smoothCurve5_equation_iff x y).mp hns.1
    have hall : ∀ (x' y' : ZMod 5), y' ^ 2 = x' ^ 3 + 7 →
        (x' = 4 ∧ y' = 1) ∨ (x' = 3 ∧ y' = 3) ∨ (x' = 2 ∧ y' = 0) ∨
        (x' = 3 ∧ y' = 2) ∨ (x' = 4 ∧ y' = 4) := by decide
    have hcrt_symm : ∀ (a : ZMod 2) (b : ZMod 3) (k : ℕ),
        (k : ZMod 2) = a → (k : ZMod 3) = b →
        (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm (a, b) = (k : ZMod (2 * 3)) := by
      intro a b k ha hb
      rw [RingEquiv.symm_apply_eq, map_natCast]
      apply Prod.ext
      · simpa using ha.symm
      · simpa using hb.symm
    have hcrt_vals :
        smoothCurve5CRTCircuit.evalOpt 4 1 = some (1 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 3 3 = some (2 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 2 0 = some (3 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 3 2 = some (4 : ZMod 5) ∧
        smoothCurve5CRTCircuit.evalOpt 4 4 = some (5 : ZMod 5) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [smooth5_crt_eval_local 4 1 true true false (by decide) (by decide) (by decide)]
        simp only [↓reduceIte]; rw [hcrt_symm 1 1 1 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_local 3 3 false false true (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 0 2 2 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_local 2 0 true false false (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 1 0 3 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_local 3 2 false true false (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 0 1 4 (by decide) (by decide)]; decide
      · rw [smooth5_crt_eval_local 4 4 true false true (by decide) (by decide) (by decide)]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcrt_symm 1 2 5 (by decide) (by decide)]; decide
    have hcheck : ∀ (x₀ y₀ : ZMod 5) (m₀ : ℕ),
        x = x₀ → y = y₀ → smoothCurve5CRTCircuit.evalOpt x₀ y₀ = some (m : ZMod 5) →
        smoothCurve5CRTCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5FullBitCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5LSBStripCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5LSBStripCircuit.evalStripOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5FullBitCircuit.evalOpt x y = some (m : ZMod 5) ∧
        smoothCurve5LSBStripCircuit.evalOpt x y = some (m : ZMod 5) ∧
        smoothCurve5LSBStripCircuit.evalStripOpt x y = some (m : ZMod 5) := by
      intro x₀ y₀ m₀ hx hy hm_eq hm₀_eq hf hl hs
      subst hx; subst hy
      have hcast : (m₀ : ZMod 5) = (m : ZMod 5) := Option.some.inj (hm₀_eq.symm.trans hm_eq)
      rw [← hcast]
      exact ⟨hf, hl, hs⟩
    rcases hall x y hcurve with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcheck 4 1 1 rfl rfl hev hcrt_vals.1 (by decide) (by decide) (by decide)
    · exact hcheck 3 3 2 rfl rfl hev hcrt_vals.2.1 (by decide) (by decide) (by decide)
    · exact hcheck 2 0 3 rfl rfl hev hcrt_vals.2.2.1 (by decide) (by decide) (by decide)
    · exact hcheck 3 2 4 rfl rfl hev hcrt_vals.2.2.2.1 (by decide) (by decide) (by decide)
    · exact hcheck 4 4 5 rfl rfl hev hcrt_vals.2.2.2.2 (by decide) (by decide) (by decide)

/-! ### 4C. Wave 21 Unified Capstone (`lsb_strip_bridge_master_theorem`) -/

/-- **Wave 21 Unified Capstone — Attacking Smuggler #1 Inside `LSB` Pasta Strips
(`lsb_strip_bridge_master_theorem`):**
Unites all four mathematical pillars in a single kernel-verified theorem:
1. **Pillar 1 (Birational Strip Isomorphism & Unbounded-`k` Low-`r`-Bit Oracles):**
   * Exact birational equivalence of `y² = (2^r q + r₀)³ + b` and `y² = x³ + b` with exact degree
     preservation `deg_q = deg_x` for every `r` on every odd prime `p > 2`;
   * On `secp256k1`, ANY `k` arbitrary Boolean cuts (`k = 2^{100}`, unbounded!) on the bottom
     `r_x + r_y ≤ 125` bits (even evaluating on free stripped quotients `(x >> r_x, y >> r_y)`)
     force `2 ^ (252 - 2 * (r_x + r_y)) < D` and `253 - 2 * (r_x + r_y) ≤ depth` (`r = 60, k = 2^{100} →
     D > 2^{132}, depth ≥ 133`; `r = 125 → 5 ≤ D`), and `2 ^ (380 - 2 * (r_x + r_y)) < D` across all
     five `secp384k1` candidates for `r_x + r_y ≤ 189`!
2. **Pillar 2 (All 512 / 768 Bit-Extraction Cuts + `B`-Formula Banks & Bit-Offset Hybrids):**
   * Universal 512-bit router equivalence + `FullBitRoutedRatCircuit`: for EVERY `B ≤ 2 ^ 125`
     on `secp256k1`, `2 ^ 252 < B ^ 2 * D` (`B = 10^6 → D > 2^{212}`; `B = 2^{60} → D > 2^{132}`;
     `B = 2^{125} → 5 ≤ D`), and `B ≤ 2 ^ 189 → 2 ^ 380 < B ^ 2 * D` across all five `secp384k1`
     candidates;
   * Affine & additive bit-offset hybrids: `B₀ * C ≤ 2 ^ 125 → 2 ^ 252 < (B₀ * C) ^ 2 * D`, so a
     single smooth rational sheet PLUS an arbitrary 512-bit offset `c(x, y) ∈ [0, 2^{60})` STILL
     forces `2 ^ 132 < deg(R)` and `133 ≤ R.depth`!
3. **Pillar 3 (Exact `k = 128` Single-Strip Wall & Cross-Strip Necessity):**
   * Exact `maxDeg = 0` upper bound at `B = 2 ^ 257` (`256` `LSB` bits of `x` + `1` `y`-sign bit);
   * Heavy-strip vs. equidistribution dichotomy for ANY `k` (including `k = 150, 200`);
   * Exact `k = 128` single-strip wall (`ρ_LW < 1/2` for balanced strips `M_r ≤ 2^{128} - 1`,
     `ρ_LW < 1` and `D = 0` vacuity for `M_r ≤ 2^{128}`);
   * Cross-strip dominance (`< 2^{-127}` same-strip pairs vs. `≥ (n - 1)(n - 1 - 2^{128}) / 2`
     cross-strip pairs), proving crossing `k = 128` requires a cross-strip correlation lemma!
4. **Pillar 4 (Paul's Loophole Test):**
   * Clean collapse on anomalous `n = p` (`B = 1, r = 0, maxDeg = 1, maxDepth = 1`, post-iso coord)
     AND smooth `#E = 6` (`WeakCurveEdge.smoothCurve5`, `B = 5` & `r = 3` low bits, `maxDeg = 0`,
     `maxDepth = 0` on raw affine `(x, y)`). -/
theorem lsb_strip_bridge_master_theorem :
    -- Pillar 1: Birational strip isomorphism + unbounded-k low-r-bit oracle bridges
    ((∀ {p : ℕ} [Fact p.Prime], 2 < p → ∀ (r r₀ : ℕ) (b : ZMod p)
        (P : MvPolynomial (Fin 2) (ZMod p)),
        stripPullback ((2 ^ r : ℕ) : ZMod p) (r₀ : ZMod p) (j0CurvePoly b) =
          j0StrippedCurvePoly ((2 ^ r : ℕ) : ZMod p) (r₀ : ZMod p) b ∧
        (stripPullback ((2 ^ r : ℕ) : ZMod p) (r₀ : ZMod p) P).totalDegree = P.totalDegree ∧
        (stripPushforward ((2 ^ r : ℕ) : ZMod p) (r₀ : ZMod p) P).totalDegree = P.totalDegree) ∧
      (∀ {r_x r_y k : ℕ}, r_x + r_y ≤ 125 →
        ∀ H : LowBitOracleCircuit Secp256k1.p r_x r_y k,
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            H.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
              some (m : ZMod Secp256k1.p)) →
          2 ^ (252 - 2 * (r_x + r_y)) < H.maxDeg) ∧
      (∀ E : LowBitOracleExprCircuit Secp256k1.p 60 0 (2 ^ 100),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          E.evalStripOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
            some (m : ZMod Secp256k1.p)) →
        133 ≤ E.maxDepth) ∧
      (∀ (c : Secp384k1CurveFloor.J0CurveParams)
          (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
          [Fact c.p.Prime] (_hn : Nat.Prime c.n)
          (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0)
          {r_x r_y k : ℕ}, r_x + r_y ≤ 189 →
          ∀ H : LowBitOracleCircuit c.p r_x r_y k,
            (∀ m, 1 ≤ m → m < c.n →
              H.evalStripOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
                (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
            2 ^ (380 - 2 * (r_x + r_y)) < H.maxDeg)) ∧
    -- Pillar 2: All 512 / 768 bit-extraction cuts + B-formula banks + affine bit-offset hybrids
    ((∀ {B : ℕ}, B ≤ 2 ^ 125 → ∀ C : FullBitRoutedRatCircuit Secp256k1.p B,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
            some (m : ZMod Secp256k1.p)) →
        2 ^ 252 < B ^ 2 * C.maxDeg) ∧
      (∀ C : FullBitRoutedRatCircuit Secp256k1.p 1_000_000,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
            some (m : ZMod Secp256k1.p)) →
        2 ^ 212 < C.maxDeg ∧ 213 ≤ C.maxDepth) ∧
      (∀ C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 125),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
            some (m : ZMod Secp256k1.p)) →
        5 ≤ C.maxDeg ∧ 3 ≤ C.maxDepth) ∧
      (∀ (c : Secp384k1CurveFloor.J0CurveParams)
          (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
          [Fact c.p.Prime] (_hn : Nat.Prime c.n)
          (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0)
          {B : ℕ}, B ≤ 2 ^ 189 →
          ∀ C : FullBitRoutedRatCircuit c.p B,
            (∀ m, 1 ≤ m → m < c.n →
              C.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
                (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
            2 ^ 380 < B ^ 2 * C.maxDeg) ∧
      (∀ (R : RatExpr Secp256k1.p) (offset : ZMod Secp256k1.p × ZMod Secp256k1.p → ℕ),
        (∀ xy, offset xy < 2 ^ 60) →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          ∃ v : ZMod Secp256k1.p,
            R.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some v ∧
            v + (offset (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m) : ZMod Secp256k1.p) =
              (m : ZMod Secp256k1.p)) →
        2 ^ 132 < max R.toRat.1.totalDegree R.toRat.2.totalDegree ∧ 133 ≤ R.depth)) ∧
    -- Pillar 3: B = 2^257 deg-0 upper bound + heavy-strip dichotomy + k = 128 wall + cross-strip necessity
    ((∃ C : FullBitRoutedRatCircuit Secp256k1.p (2 ^ 257),
        C.maxDeg = 0 ∧ C.maxDepth = 0 ∧
        ∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) ∧
      (∀ k s D : ℕ, 130 ≤ s →
        ∀ P Q : ℕ → MvPolynomial (Fin 2) (ZMod Secp256k1.p),
          (∀ r₀ < 2 ^ k, max (P r₀).totalDegree (Q r₀).totalDegree ≤ D) →
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            let r₀ := (AlgebraicFloor.ptX m).val % 2 ^ k
            MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) ≠ 0 ∧
            MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (P r₀) /
              MvPolynomial.eval ![stripQuot (2 ^ k) (AlgebraicFloor.ptX m), AlgebraicFloor.ptY m] (Q r₀) =
              (m : ZMod Secp256k1.p)) →
          (∀ r₀ : ℕ, ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m =>
            (AlgebraicFloor.ptX m).val % 2 ^ k = r₀).card ≤ 2 ^ s) ∨
          2 ^ (2 * s - 260) < D) ∧
      (∀ M_r : ℕ, M_r ≤ 2 ^ 128 - 1 →
        lwSingleStripRatio Secp256k1.n M_r < 1 / 2 ∧
        M_r * (M_r - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * 0 + 2)) ∧
      (∀ (sig : ℕ → ℕ),
        (∀ r : ℕ, ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun m => sig m = r).card ≤ 2 ^ 128) →
        2 ^ 127 * (sameStripPairs (Finset.Icc 1 (Secp256k1.n - 1)) sig).card <
          (orderedPairs (Finset.Icc 1 (Secp256k1.n - 1))).card ∧
        (Secp256k1.n - 1) * (Secp256k1.n - 1 - 2 ^ 128) ≤
          2 * (crossStripPairs (Finset.Icc 1 (Secp256k1.n - 1)) sig).card)) ∧
    -- Pillar 4: Paul's Loophole Test (anomalous n = p AND smooth #E = 6)
    ((let g5 := WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5;
        WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
        Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
        (anomalousFullBitCircuit 5 g5).maxDeg = 1 ∧
        (anomalousFullBitCircuit 5 g5).maxDepth = 1 ∧
        ∀ (x : ℕ) (y : ZMod 5),
          (anomalousFullBitCircuit 5 g5).evalOpt
            (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5)) ∧
      (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
        smoothCurve5FullBitCircuit.maxDeg = 0 ∧
        smoothCurve5LSBStripCircuit.toPolyCircuit.maxDeg = 0 ∧
        ∀ m : ℕ, 1 ≤ m → m < 6 →
          ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
            m • WeakCurveEdge.smoothG5 = .some x y hns ∧
            smoothCurve5FullBitCircuit.evalOpt x y = some (m : ZMod 5) ∧
            smoothCurve5LSBStripCircuit.evalOpt x y = some (m : ZMod 5))) := by
  refine ⟨⟨?_, fun hr H hH => (secp256k1_lowBitOracle_strip_deg_floor hr H hH).2,
      secp256k1_lowBitOracle_milestones.2.1,
      fun c hc _ hn G hG_ne hG_ord _ _ _ hr H hH =>
        (secp384k1_lowBitOracle_strip_deg_floor c hc hn G hG_ne hG_ord hr H hH).2⟩,
    ⟨fun hB C hC => (secp256k1_fullBitRouted_deg_floor hB C hC).2.1,
      secp256k1_fullBitRouted_milestones.1,
      secp256k1_fullBitRouted_milestones.2.2.2,
      fun c hc _ hn G hG_ne hG_ord _ hB C hC =>
        (secp384k1_fullBitRouted_deg_floor c hc hn G hG_ne hG_ord hB C hC).2.1,
      secp256k1_singleSheet_plus_60bit_offset_floor⟩,
    ⟨lsb_full_256_plus_ysign_deg0_upper_bound.1,
      secp256k1_heavy_strip_vs_equidistribution_dichotomy,
      fun M_r hM => ⟨(secp256k1_k128_single_strip_wall.{0}.2.1 M_r hM).1,
        (secp256k1_k128_single_strip_wall.{0}.2.1 M_r hM).2.2⟩,
      fun sig hbal => ⟨(secp256k1_cross_strip_necessity_above_k128 sig hbal).2.1,
        (secp256k1_cross_strip_necessity_above_k128 sig hbal).2.2⟩⟩,
    ⟨?_, ?_⟩⟩
  · intro p hp hp2 r r₀ b P
    have hbir := strip_curve_birational_equiv (coprime_two_pow_of_odd_prime hp2 r) r₀ b
    exact ⟨hbir.1, (hbir.2.2.1 P).1, (hbir.2.2.1 P).2⟩
  · rcases lsb_strip_bridge_paul_loophole_test.1.2 with ⟨hΔ, hcard, hdeg, hdep, _, _, heval⟩
    exact ⟨hΔ, hcard, hdeg, hdep, fun x y => (heval x y).1⟩
  · rcases lsb_strip_bridge_paul_loophole_test.2 with ⟨hcard, hdegF, _, hdegL, _, heval⟩
    refine ⟨hcard, hdegF, hdegL, fun m hm1 hm6 => ?_⟩
    obtain ⟨x, y, hns, hpt, hf, hl, _⟩ := heval m hm1 hm6
    exact ⟨x, y, hns, hpt, hf, hl⟩

end Pillar4PaulLoopholeAndCapstone

end RhoFloor.LSBStripAlgebraBridgeFloor
