module

public import RhoFloor.LSBStripAlgebraBridgeFloor

/-!
# Dual `LSB`/`MSB` Limb-Splitting Bridge (`251 / 256` Splits Closed), Multi-Limb & Shared-Wire Cross-Strip Hybrids, and Shift-Coherent Anti-Coherence Floors

Wave 21 (`RhoFloor.LSBStripAlgebraBridgeFloor`) proved exact birational strip equivalence and
exponential degree/depth lower bounds for arbitrary unbounded Boolean oracles reading the bottom
`k ≤ 125` `LSB` bits of `x` (closing `k ∈ [0, 125]` on `secp256k1` and `k ∈ [0, 189]` on all five
384-bit `secp384k1` candidates), while diagnosing the exact `k = 128` single-strip wall where
balanced strips hold `≤ 2^{128}` points and cross-strip relations carry `> 1 - 2^{-127}` of all
group-law pairs.

This module closes the complementary high-`k` half (`k ∈ [131, 256]`) and pushes past `B = 2^{128}`
into structured multi-limb, shared-wire, and shift-coherent cross-strip circuits across four
mathematically airtight pillars:

1. **Section 1 (Pillar 1) — Dual `LSB`/`MSB` Limb-Splitting Bridge (`x = 2^k q + r`, Closing
   `251 / 256` Splits on `secp256k1` and `379 / 384` Splits on All Five `secp384k1` Candidates):**
   * For ANY bit-split position `k : ℕ`, defines the Euclidean limb pair
     `(q, r) = (limbQuot k x, limbRem k x) = (⌊x / 2^k⌋, x mod 2^k)` satisfying
     `(2^k : ZMod p) * q + r = x`.
   * Proves the **High-`k` Quotient-Interval Linearization Identity**
     (`limbRem_eq_sub_two_pow_mul`): on every fixed top-prefix interval `x.val / 2^k = q₀`
     (at most `2^{w - k}` intervals whenever `p ≤ 2^w`, e.g., `w = 256` on `secp256k1` and
     `w = 384` on all five `secp384k1` candidates!), the `LSB` remainder equals the exact degree-`1`
     polynomial `r = x - (2^k * q₀ : ZMod p)` — inducing the 4-variable linearization homomorphism
     `highLimbLinearize p k q₀ : 𝔽_p[X, Y, Q, R] →ₐ[𝔽_p] 𝔽_p[X, Y]` with **ZERO degree inflation**
     (`highLimbLinearize_totalDegree_le`), dual to `lowLimbLinearize p k r₀`!
   * Formalizes 4-variable rational expressions `RatExpr4 p`, `DualLimbHybridCircuit p k`, and
     `DualLimbExprCircuit p k` with unbounded Boolean oracle branching on the shorter half
     `min(k, w - k)`:
     - **Low-`k` regime (`k ≤ 125` on `secp256k1`, `k ≤ 189` on `secp384k1`):**
       **`2^{252 - 2k} < D`**, **`253 - 2k ≤ depth`** (`secp384k1`: `2^{380 - 2k} < D`).
     - **High-`k` regime (`131 ≤ k ≤ 256` on `secp256k1`, `195 ≤ k ≤ 384` on `secp384k1`):**
       **`2^{2k - 260} < D`**, **`2k - 259 ≤ depth`** (`k = 131 → 5 ≤ D`; `k = 160 → 2^{60} < D`;
       `k = 200 → 2^{140} < D, 141 ≤ depth`; `k = 250 → 2^{240} < D, 241 ≤ depth`;
       `secp384k1`: `195 ≤ k ≤ 384 → 2^{2k - 388} < D`).
     - **Unified 251-of-256 Waist Theorem (`secp256k1_dualLimb_251_of_256_closed`):**
       explicitly certifies that **251 of 256** split positions in `Fin 256` (and **252 of 257** in
       `Fin 257` — EVERY `k` outside the 5-bit middle waist `{126, 127, 128, 129, 130}`!) force
       `2^{252 - 2 * min k (256 - k)} < D`, `5 ≤ D`, and `3 ≤ depth`, and `379 / 384` splits on all
       five `secp384k1` candidates (`secp384k1_dualLimb_379_of_384_closed`)!

2. **Section 2 (Pillar 2) — Multi-Limb Word-Split Hybrids (4×64-Bit CPU Limbs & 3-Limb Outer
   Splits) and Shared-Wire Cross-Strip Circuits Past `B = 2^{128}`:**
   * Formalizes **Three-Limb Outer-Split Hybrids** (`TriLimbHybridCircuit p k₁ k₂`, 5-variable
     rational functions of `(x, y, q_hi, m_mid, r_lo)` with unbounded Boolean oracle on outer limbs
     `(q_hi, r_lo)`): fixing both outer limbs linearizes the middle limb with **ZERO degree
     inflation**, forcing `2^{252 - 2(k₁ + (256 - k₂))} < D` whenever `k₁ + (256 - k₂) ≤ 125`
     (crushing 64-bit CPU word splits `k = 64` and `k = 192` to `2^{124} < D, 125 ≤ depth`, outer
     `32 + 32`-bit halves to `2^{124} < D`, outer `60 + 60`-bit windows to `2^{12} < D`, and BOTH
     outer 64-bit CPU words `w₀, w₅` simultaneously on all five `secp384k1` candidates to
     `2^{124} < D`!).
   * Formalizes **Shared-Wire Cross-Strip Circuits (`SharedWireStripCircuit p B S`)**: even with
     **`B = 2^{256}` or `B = 2^{512}` strips** (reading ALL 512 bits way past `k = 128`!), if all
     `B` strips route through a shared algebraic wire bank using `S ≤ 125` selector control bits
     (or `C ≤ 2^{125}` distinct effective wire-combination recipes across all `B` strips!), then
     **`2^{252} < C^2 * D`** and **`2^{252} < C^2 * 2^{combDepth + bankDepth}`** (completely
     independent of `B`, plus `2^{380} < C^2 * D` across all five `secp384k1` candidates even at
     `B = 2^{768}`)!

3. **Section 3 (Pillar 3) — Carry-Bounded / Shift-Coherent Cross-Strip Circuits
   (`cross_strip_coherence_deg_floor`):**
   * Constructs the exact bivariate elliptic-curve shift polynomial `j0ShiftPoly b xR yR D P`
     (`totalDegree ≤ 3 D`) and cross-strip obstruction `j0CrossShiftPoly b xR yR D P₁ Q₁ P₂ Q₂ c`
     (`totalDegree ≤ 4 D`), proving via `j0_poly_zeros_card_le` that every non-shift-equivalent
     transition pair `(r₁, r₂)` (`¬ IsZeroOnCurve b (j0CrossShiftPoly ...)`) holds **at most
     `12 * D + 2`** shifted points!
   * Proves **`cross_strip_coherence_deg_floor`**: on ANY set `S` of `M` curve points whose strip
     transitions `r(P) ↦ r(P + s G)` fall into at most `T` non-shift-equivalent difference-relation
     classes (even with `B = 2^{256}` strips!), **`M ≤ T * (12 * D + 2)`** (so
     `M > T * (12 * D + 2)` is impossible) and **`M / (12 * T) ≤ D`** — yielding **`2^{252} < D`**
     at `T = 1` and **`2^{190} < D`** (in fact `2^{192} < D`) at `T = 2^{60}` on `secp256k1`!
   * Proves automatic non-degeneracy via `RationalHalfFloor.generic_shift_transcendental` for
     carry-bounded shared-sheet circuits `R_r = P₀ / Q₀ + offset(r)` with **`B = 2^{256}` distinct
     strips** and `T` non-trivial carry jumps (`δ ≠ s`), PLUS an unconditional arbitrary-branch
     anti-coherence bound (`2^{252} < T^2 * D` for `T ≤ 2^{125}`, zero non-degeneracy hypothesis!),
     proving that escaping past `k = 128` forces **anti-coherent (`> 2^{125}` unrelated transition
     pairs)** cross-strip behavior!

4. **Section 4 (Pillar 4) — Exact Middle-Waist (`k = 128`) Diagnosis, Paul's `n = p` & Smooth
   `#E = 6` Loophole Test, and Unified Capstone (`dual_limb_and_cross_strip_master_theorem`):**
   * Diagnoses the exact 5-bit waist `{126, 127, 128, 129, 130}` — proving the bonus shoulder bound
     that `k = 126` and `k = 130` STILL force **`1 ≤ D`** (ruling out ALL `D = 0` circuits at
     **`253 / 256`** split positions!), while `k = 128` hits the exact two-sided `2^{128}` wall.
   * Verifies Paul's Loophole Test directly on `DualLimbExprCircuit` and `SharedWireStripCircuit`:
     anomalous `n = p` (`anomCurve5`, transparently acting on post-isomorphism additive coordinate
     `anomCurve5Iso`, plus Smart's `oneClockNonSplitExt`) collapses to **`maxDeg = 1, maxDepth = 1`**
     for **EVERY `k : ℕ`** with `0` oracle bits; smooth `#E = 6` (`WeakCurveEdge.smoothCurve5`, on
     **raw affine `(x, y)`**) collapses cleanly to **`maxDeg = 0, maxDepth = 0`**.
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace RhoFloor.DualLimbBridgeFloor

open scoped Polynomial
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.StructuredScissorBridgeFloor
open RhoFloor.LSBStripAlgebraBridgeFloor

/-! ## Section 1 (Pillar 1): Dual `LSB`/`MSB` Limb-Splitting Bridge (`x = 2^k q + r`, Closing `251 / 256` Splits!) -/

section Pillar1DualLimbBridge

/-! ### 1A. Euclidean Limb Coordinates, Interval Counts, & Zero-Degree-Inflation Linearization -/

/-- Natural-number top quotient limb `⌊x.val / 2^k⌋` for bit-split position `k`. -/
def limbQuotNat {p : ℕ} (k : ℕ) (x : ZMod p) : ℕ :=
  x.val / 2 ^ k

/-- Natural-number bottom remainder limb `x.val % 2^k` for bit-split position `k`. -/
def limbRemNat {p : ℕ} (k : ℕ) (x : ZMod p) : ℕ :=
  stripRem (2 ^ k) x

/-- Field-valued top quotient limb `q = (⌊x.val / 2^k⌋ : ZMod p) = stripQuot (2^k) x`. -/
def limbQuot {p : ℕ} (k : ℕ) (x : ZMod p) : ZMod p :=
  stripQuot (2 ^ k) x

/-- Field-valued bottom remainder limb `r = (x.val % 2^k : ZMod p)`. -/
def limbRem {p : ℕ} (k : ℕ) (x : ZMod p) : ZMod p :=
  (stripRem (2 ^ k) x : ZMod p)

/-- **Exact Euclidean Limb Decomposition in `ZMod p`:**
For every `k : ℕ` and every `x : ZMod p`, `((2 ^ k : ℕ) : ZMod p) * limbQuot k x + limbRem k x = x`. -/
theorem limb_decomp {p : ℕ} [NeZero p] (k : ℕ) (x : ZMod p) :
    ((2 ^ k : ℕ) : ZMod p) * limbQuot k x + limbRem k x = x :=
  strip_affine_decomp (2 ^ k) x

/-- **High-`k` Quotient-Interval Linearization Identity (`limbRem_eq_sub_two_pow_mul`):**
Whenever `x` lies in the fixed top-prefix interval `x.val / 2 ^ k = q₀`, the bottom `LSB` limb
`limbRem k x = x mod 2^k` equals the **EXACT degree-`1` polynomial `x - (2^k * q₀ : ZMod p)`**! -/
theorem limbRem_eq_sub_two_pow_mul {p : ℕ} [NeZero p] {k q₀ : ℕ} {x : ZMod p}
    (hq : limbQuotNat k x = q₀) :
    limbRem k x = x - ((2 ^ k * q₀ : ℕ) : ZMod p) := by
  have hdec := limb_decomp k x
  have hq_cast : limbQuot k x = (q₀ : ZMod p) := by
    unfold limbQuot stripQuot
    unfold limbQuotNat at hq
    rw [hq]
  rw [hq_cast, ← Nat.cast_mul] at hdec
  linear_combination hdec

/-- **Low-`k` Remainder-Strip Linearization Identity (`limbQuot_eq_inv_mul_sub`):**
Whenever `(2 ^ k : ZMod p) ≠ 0` and `x.val % 2 ^ k = r₀`, the top quotient limb `limbQuot k x`
equals the **EXACT degree-`1` polynomial `(2^k)⁻¹ * (x - r₀)`**! -/
theorem limbQuot_eq_inv_mul_sub {p : ℕ} [Fact p.Prime] {k r₀ : ℕ} {x : ZMod p}
    (h2k : ((2 ^ k : ℕ) : ZMod p) ≠ 0) (hr : limbRemNat k x = r₀) :
    limbQuot k x = ((2 ^ k : ℕ) : ZMod p)⁻¹ * (x - (r₀ : ZMod p)) := by
  unfold limbQuot
  rw [stripQuot_eq_inv_mul_sub h2k]
  unfold limbRemNat at hr
  rw [hr]

/-- Whenever `p ≤ 2 ^ w` and `k ≤ w`, the top quotient limb `x.val / 2 ^ k` takes strictly fewer
than `2 ^ (w - k)` values (so at most `2 ^ (w - k)` fixed quotient intervals cover all of `ZMod p`)! -/
theorem limbQuotNat_lt_two_pow {p w k : ℕ} [NeZero p] (hpw : p ≤ 2 ^ w) (hkw : k ≤ w)
    (x : ZMod p) :
    limbQuotNat k x < 2 ^ (w - k) := by
  unfold limbQuotNat
  apply Nat.div_lt_of_lt_mul
  have hx : x.val < 2 ^ w := lt_of_lt_of_le x.val_lt hpw
  have hpow : 2 ^ w = 2 ^ k * 2 ^ (w - k) := by
    rw [← pow_add]
    exact congrArg (2 ^ ·) (by omega)
  omega

/-- For any `k : ℕ`, the bottom remainder limb `x.val % 2 ^ k` is strictly below `2 ^ k`. -/
theorem limbRemNat_lt_two_pow {p : ℕ} (k : ℕ) (x : ZMod p) :
    limbRemNat k x < 2 ^ k :=
  Nat.mod_lt _ (by positivity)

private theorem mvpoly2_totalDegree_sum_le {p : ℕ} {α : Type*} (s : Finset α)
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

private theorem mvpoly2_totalDegree_pow_le {p : ℕ} (P : MvPolynomial (Fin 2) (ZMod p)) (e : ℕ) :
    (P ^ e).totalDegree ≤ e * P.totalDegree := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_right ih _)

private theorem mvpoly2_totalDegree_prod_le {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin 2) (ZMod p)) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- **Zero-Degree-Inflation Substitution Lemma (`mvpoly_aeval_linear_totalDegree_le`):**
For ANY arity `m : ℕ` and ANY substitution `φ : Fin m → 𝔽_p[X, Y]` whose images ALL have
`totalDegree ≤ 1`, substituting `φ` into ANY `m`-variable polynomial `P ∈ 𝔽_p[X_0, ..., X_{m-1}]`
**NEVER increases total degree**: `(MvPolynomial.aeval φ P).totalDegree ≤ P.totalDegree`! -/
theorem mvpoly_aeval_linear_totalDegree_le {p m : ℕ}
    (φ : Fin m → MvPolynomial (Fin 2) (ZMod p))
    (hlin : ∀ i : Fin m, (φ i).totalDegree ≤ 1)
    (P : MvPolynomial (Fin m) (ZMod p)) :
    (MvPolynomial.aeval φ P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply mvpoly2_totalDegree_sum_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have hprod_eq : (d.prod fun i e => φ i ^ e) = ∏ i : Fin m, φ i ^ (d i) :=
    Finsupp.prod_fintype d (fun i e => φ i ^ e) (fun _ => pow_zero _)
  rw [hprod_eq]
  have hC : (algebraMap (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) (P.coeff d)).totalDegree = 0 := by
    change (MvPolynomial.C (P.coeff d)).totalDegree = 0
    exact MvPolynomial.totalDegree_C _
  have hsum_deg : ∑ i : Fin m, (φ i ^ d i).totalDegree ≤ ∑ i : Fin m, d i := by
    apply Finset.sum_le_sum
    intro i _
    calc (φ i ^ d i).totalDegree
        ≤ d i * (φ i).totalDegree := mvpoly2_totalDegree_pow_le (φ i) (d i)
      _ ≤ d i * 1 := Nat.mul_le_mul_left _ (hlin i)
      _ = d i := mul_one _
  have hd_le : ∑ i : Fin m, d i ≤ P.totalDegree := by
    have h := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  calc (algebraMap (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) (P.coeff d) *
          ∏ i : Fin m, φ i ^ d i).totalDegree
      ≤ (algebraMap (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) (P.coeff d)).totalDegree +
          (∏ i : Fin m, φ i ^ d i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i : Fin m, (φ i ^ d i).totalDegree := by
        rw [hC]; exact Nat.add_le_add_left (mvpoly2_totalDegree_prod_le _ _) 0
    _ ≤ P.totalDegree := by omega

private theorem mvpoly2_totalDegree_X_le {p : ℕ} (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
  unfold MvPolynomial.X
  exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)

/-- **High-`k` Quotient-Interval 4-Variable Linearization (`highLimbLinearize p k q₀`):**
Substitutes `(X, Y, Q, R) ↦ (X, Y, q₀, X - 2^k q₀)` into any 4-variable polynomial
`P ∈ 𝔽_p[X, Y, Q, R]`, preserving `totalDegree ≤ P.totalDegree` with **ZERO degree inflation**! -/
noncomputable def highLimbLinearize (p k q₀ : ℕ) :
    MvPolynomial (Fin 4) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0,
      MvPolynomial.X 1,
      MvPolynomial.C (q₀ : ZMod p),
      MvPolynomial.X 0 - MvPolynomial.C ((2 ^ k * q₀ : ℕ) : ZMod p)]

/-- **Low-`k` Remainder-Strip 4-Variable Linearization (`lowLimbLinearize p k r₀`):**
Substitutes `(X, Y, Q, R) ↦ (X, Y, (2^k)⁻¹ · (X - r₀), r₀)` into any 4-variable polynomial
`P ∈ 𝔽_p[X, Y, Q, R]`, preserving `totalDegree ≤ P.totalDegree` with **ZERO degree inflation**! -/
noncomputable def lowLimbLinearize (p k r₀ : ℕ) :
    MvPolynomial (Fin 4) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0,
      MvPolynomial.X 1,
      MvPolynomial.C (((2 ^ k : ℕ) : ZMod p)⁻¹) * (MvPolynomial.X 0 - MvPolynomial.C (r₀ : ZMod p)),
      MvPolynomial.C (r₀ : ZMod p)]

/-- **ZERO Degree Inflation Under High-`k` Quotient-Interval Linearization!** -/
theorem highLimbLinearize_totalDegree_le (p k q₀ : ℕ) (P : MvPolynomial (Fin 4) (ZMod p)) :
    (highLimbLinearize p k q₀ P).totalDegree ≤ P.totalDegree := by
  apply mvpoly_aeval_linear_totalDegree_le
  intro i
  fin_cases i
  · exact mvpoly2_totalDegree_X_le 0
  · exact mvpoly2_totalDegree_X_le 1
  · change (MvPolynomial.C (q₀ : ZMod p) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · change (MvPolynomial.X 0 - MvPolynomial.C ((2 ^ k * q₀ : ℕ) : ZMod p) :
        MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1
    exact le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (mvpoly2_totalDegree_X_le 0) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))

/-- **ZERO Degree Inflation Under Low-`k` Remainder-Strip Linearization!** -/
theorem lowLimbLinearize_totalDegree_le (p k r₀ : ℕ) (P : MvPolynomial (Fin 4) (ZMod p)) :
    (lowLimbLinearize p k r₀ P).totalDegree ≤ P.totalDegree := by
  apply mvpoly_aeval_linear_totalDegree_le
  intro i
  fin_cases i
  · exact mvpoly2_totalDegree_X_le 0
  · exact mvpoly2_totalDegree_X_le 1
  · change (MvPolynomial.C (((2 ^ k : ℕ) : ZMod p)⁻¹) *
        (MvPolynomial.X 0 - MvPolynomial.C (r₀ : ZMod p)) :
        MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (mvpoly2_totalDegree_X_le 0) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
  · change (MvPolynomial.C (r₀ : ZMod p) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1

/-- Exact evaluation agreement of `highLimbLinearize p k q₀` on every `(x, y)` in interval
`x.val / 2 ^ k = q₀`. -/
theorem eval_highLimbLinearize {p : ℕ} [NeZero p] {k q₀ : ℕ} {x y : ZMod p}
    (hq : limbQuotNat k x = q₀) (P : MvPolynomial (Fin 4) (ZMod p)) :
    MvPolynomial.eval ![x, y] (highLimbLinearize p k q₀ P) =
      MvPolynomial.eval ![x, y, limbQuot k x, limbRem k x] P := by
  have hq_eq : limbQuot k x = (q₀ : ZMod p) := by
    unfold limbQuot stripQuot
    unfold limbQuotNat at hq
    rw [hq]
  have hr_eq : limbRem k x = x - ((2 ^ k * q₀ : ℕ) : ZMod p) :=
    limbRem_eq_sub_two_pow_mul hq
  induction P using MvPolynomial.induction_on with
  | C c => simp [highLimbLinearize]
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    fin_cases i <;> simp [highLimbLinearize, hq_eq, hr_eq]

/-- Exact evaluation agreement of `lowLimbLinearize p k r₀` on every `(x, y)` in strip
`x.val % 2 ^ k = r₀`. -/
theorem eval_lowLimbLinearize {p : ℕ} [Fact p.Prime] {k r₀ : ℕ} {x y : ZMod p}
    (h2k : ((2 ^ k : ℕ) : ZMod p) ≠ 0) (hr : limbRemNat k x = r₀)
    (P : MvPolynomial (Fin 4) (ZMod p)) :
    MvPolynomial.eval ![x, y] (lowLimbLinearize p k r₀ P) =
      MvPolynomial.eval ![x, y, limbQuot k x, limbRem k x] P := by
  have hq_eq : limbQuot k x = ((2 ^ k : ℕ) : ZMod p)⁻¹ * (x - (r₀ : ZMod p)) :=
    limbQuot_eq_inv_mul_sub h2k hr
  have hr_eq : limbRem k x = (r₀ : ZMod p) := by
    unfold limbRem
    unfold limbRemNat at hr
    rw [hr]
  induction P using MvPolynomial.induction_on with
  | C c => simp [lowLimbLinearize]
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    fin_cases i <;> simp [lowLimbLinearize, hq_eq, hr_eq]

/-! ### 1B. 4-Variable Rational Expressions (`RatExpr4 p`), `DualLimbHybridCircuit p k`, & `DualLimbExprCircuit p k` -/

/-- Fan-in-2 rational arithmetic expression over `𝔽_p = ZMod p` with ALL FOUR Euclidean limb inputs
`(X, Y, Q, R)` (`Q = ⌊x / 2^k⌋`, `R = x mod 2^k`) and `+`, `-`, `*`, `/` gates. -/
inductive RatExpr4 (p : ℕ) : Type where
  | const (c : ZMod p) : RatExpr4 p
  | varX : RatExpr4 p
  | varY : RatExpr4 p
  | varQ : RatExpr4 p
  | varR : RatExpr4 p
  | add (l r : RatExpr4 p) : RatExpr4 p
  | sub (l r : RatExpr4 p) : RatExpr4 p
  | mul (l r : RatExpr4 p) : RatExpr4 p
  | div (l r : RatExpr4 p) : RatExpr4 p

namespace RatExpr4

/-- Fan-in-2 algebraic depth of a 4-variable rational expression `RatExpr4 p`. -/
def depth {p : ℕ} : RatExpr4 p → ℕ
  | .const _ => 0
  | .varX => 0
  | .varY => 0
  | .varQ => 0
  | .varR => 0
  | .add l r => max l.depth r.depth + 1
  | .sub l r => max l.depth r.depth + 1
  | .mul l r => max l.depth r.depth + 1
  | .div l r => max l.depth r.depth + 1

/-- Exact semantics of `RatExpr4 p` on `(x, y, q, r)`, returning `none` on division by zero. -/
def evalOpt {p : ℕ} [Fact p.Prime] (x y q r : ZMod p) : RatExpr4 p → Option (ZMod p)
  | .const c => some c
  | .varX => some x
  | .varY => some y
  | .varQ => some q
  | .varR => some r
  | .add l rExpr =>
      match l.evalOpt x y q r, rExpr.evalOpt x y q r with
      | some a, some b => some (a + b)
      | _, _ => none
  | .sub l rExpr =>
      match l.evalOpt x y q r, rExpr.evalOpt x y q r with
      | some a, some b => some (a - b)
      | _, _ => none
  | .mul l rExpr =>
      match l.evalOpt x y q r, rExpr.evalOpt x y q r with
      | some a, some b => some (a * b)
      | _, _ => none
  | .div l rExpr =>
      match l.evalOpt x y q r, rExpr.evalOpt x y q r with
      | some a, some b => if b = 0 then none else some (a / b)
      | _, _ => none

/-- Strassen division elimination compiling any `RatExpr4 p` to `(num, den) ∈ 𝔽_p[X, Y, Q, R]²`. -/
noncomputable def toRat {p : ℕ} :
    RatExpr4 p → MvPolynomial (Fin 4) (ZMod p) × MvPolynomial (Fin 4) (ZMod p)
  | .const c => (MvPolynomial.C c, 1)
  | .varX => (MvPolynomial.X 0, 1)
  | .varY => (MvPolynomial.X 1, 1)
  | .varQ => (MvPolynomial.X 2, 1)
  | .varR => (MvPolynomial.X 3, 1)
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

/-- Embed any 2-variable `RatExpr p` into `RatExpr4 p` preserving depth and semantics. -/
def ofRatExpr {p : ℕ} : RatExpr p → RatExpr4 p
  | .const c => .const c
  | .varX => .varX
  | .varY => .varY
  | .add l r => .add (ofRatExpr l) (ofRatExpr r)
  | .sub l r => .sub (ofRatExpr l) (ofRatExpr r)
  | .mul l r => .mul (ofRatExpr l) (ofRatExpr r)
  | .div l r => .div (ofRatExpr l) (ofRatExpr r)

theorem ofRatExpr_depth {p : ℕ} (e : RatExpr p) : (ofRatExpr e).depth = e.depth := by
  induction e with
  | const _ | varX | varY => rfl
  | add _ _ ihl ihr | sub _ _ ihl ihr | mul _ _ ihl ihr | div _ _ ihl ihr =>
    simp [ofRatExpr, depth, RatExpr.depth, ihl, ihr]

/-- Every depth-`d` `RatExpr4 p` compiles to `(num, den)` with `max deg(num) deg(den) ≤ 2 ^ d`. -/
theorem maxDegree_le_two_pow_depth {p : ℕ} (E : RatExpr4 p) :
    max E.toRat.1.totalDegree E.toRat.2.totalDegree ≤ 2 ^ E.depth := by
  induction E with
  | const c => simp [toRat, depth]
  | varX | varY | varQ | varR =>
    simp only [toRat, depth, pow_zero, MvPolynomial.totalDegree_one, max_le_iff]
    refine ⟨?_, Nat.zero_le 1⟩
    unfold MvPolynomial.X
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)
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
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth =
        2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring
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
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth =
        2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring
    refine max_le ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | mul l r ihl ihr | div l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth =
        2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring
    refine max_le ?_ ?_
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

/-- Exact correctness of Strassen division elimination for `RatExpr4 p`. -/
theorem evalOpt_eq_div {p : ℕ} [Fact p.Prime] (E : RatExpr4 p) (x y q r val : ZMod p)
    (h : E.evalOpt x y q r = some val) :
    MvPolynomial.eval ![x, y, q, r] E.toRat.2 ≠ 0 ∧
    MvPolynomial.eval ![x, y, q, r] E.toRat.1 /
      MvPolynomial.eval ![x, y, q, r] E.toRat.2 = val := by
  induction E generalizing val with
  | const c => simp only [evalOpt, Option.some.injEq] at h; subst h; simp [toRat]
  | varX | varY | varQ | varR =>
    simp only [evalOpt, Option.some.injEq] at h; subst h; simp [toRat]
  | add l rE ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y q r <;> cases hr : rE.evalOpt x y q r <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_add, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | sub l rE ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y q r <;> cases hr : rE.evalOpt x y q r <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_sub, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | mul l rE ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y q r <;> cases hr : rE.evalOpt x y q r <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | div l rE ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y q r <;> cases hr : rE.evalOpt x y q r <;> simp [hl, hr] at h
    rename_i a b
    rcases h with ⟨hb0, rfl⟩
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    have hp2_ne : MvPolynomial.eval ![x, y, q, r] rE.toRat.1 ≠ 0 := by
      intro hp0
      rw [hp0, zero_div] at hdiv2
      exact hb0 hdiv2.symm
    simp only [toRat, map_mul]
    refine ⟨mul_ne_zero hq1 hp2_ne, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2, hp2_ne]

end RatExpr4

/-- Which half of the Euclidean limb split `x = 2^k q + r` the unbounded Boolean oracle reads:
* `.lowRem`: bottom `k` bits `r = x.val % 2^k` (shorter half when `k ≤ w / 2`);
* `.highQuot`: top `w - k` bits `q = x.val / 2^k` (shorter half when `k > w / 2`). -/
inductive LimbOracleSide : Type where
  | lowRem
  | highQuot
deriving DecidableEq

/-- Extract the integer key inspected by a `LimbOracleSide` at split position `k`. -/
def LimbOracleSide.extract {p : ℕ} (k : ℕ) (x : ZMod p) : LimbOracleSide → ℕ
  | .lowRem => limbRemNat k x
  | .highQuot => limbQuotNat k x

/-- Canonical shorter-half side for a `w`-bit prime (`p ≤ 2^w`) at split position `k`:
`.lowRem` when `k ≤ w - k`, `.highQuot` otherwise. -/
def shorterLimbSide (w k : ℕ) : LimbOracleSide :=
  if k ≤ w - k then .lowRem else .highQuot

/-- **Dual `LSB`/`MSB` Limb-Splitting Hybrid Circuit (`DualLimbHybridCircuit p k`):**
Splits `x = 2^k q + r` into `(q, r) = (limbQuot k x, limbRem k x)`, allows **ARBITRARILY MANY**
(`oracleCuts : ℕ`, completely unbounded!) Boolean oracle cuts reading the chosen limb half
(`side.extract k x`) plus `yBits` low bits of `y`, and evaluates a **4-variable** rational function
`num s / den s` directly on `(x, y, q, r)`! -/
structure DualLimbHybridCircuit (p k : ℕ) where
  side : LimbOracleSide
  yBits : ℕ
  oracleCuts : ℕ
  cuts : Fin oracleCuts → ℕ → (Fin yBits → Bool) → Bool
  num : (Fin oracleCuts → Bool) → MvPolynomial (Fin 4) (ZMod p)
  den : (Fin oracleCuts → Bool) → MvPolynomial (Fin 4) (ZMod p)

namespace DualLimbHybridCircuit

def signature {p k : ℕ} (H : DualLimbHybridCircuit p k) (x y : ZMod p) :
    Fin H.oracleCuts → Bool :=
  fun i => H.cuts i (H.side.extract k x) (lsbSig H.yBits y.val)

noncomputable def maxDeg {p k : ℕ} (H : DualLimbHybridCircuit p k) : ℕ :=
  Finset.univ.sup fun s : Fin H.oracleCuts → Bool =>
    max (H.num s).totalDegree (H.den s).totalDegree

theorem branch_maxDeg_le {p k : ℕ} (H : DualLimbHybridCircuit p k)
    (s : Fin H.oracleCuts → Bool) :
    max (H.num s).totalDegree (H.den s).totalDegree ≤ H.maxDeg :=
  Finset.le_sup
    (f := fun b : Fin H.oracleCuts → Bool => max (H.num b).totalDegree (H.den b).totalDegree)
    (Finset.mem_univ s)

noncomputable def evalOpt {p k : ℕ} [Fact p.Prime] (H : DualLimbHybridCircuit p k)
    (x y : ZMod p) : Option (ZMod p) :=
  let s := H.signature x y
  let q := limbQuot k x
  let r := limbRem k x
  let d := MvPolynomial.eval ![x, y, q, r] (H.den s)
  if d = 0 then none else some (MvPolynomial.eval ![x, y, q, r] (H.num s) / d)

theorem evalOpt_eq_some_iff {p k : ℕ} [Fact p.Prime] (H : DualLimbHybridCircuit p k)
    (x y val : ZMod p) :
    H.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y, limbQuot k x, limbRem k x] (H.den (H.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![x, y, limbQuot k x, limbRem k x] (H.num (H.signature x y)) /
        MvPolynomial.eval ![x, y, limbQuot k x, limbRem k x] (H.den (H.signature x y)) = val := by
  unfold evalOpt; dsimp only; split_ifs with hd <;> simp [hd]

end DualLimbHybridCircuit

/-- **Expression-Depth-Tracked Dual-Limb Circuit (`DualLimbExprCircuit p k`):**
Uses actual `RatExpr4 p` arithmetic expressions on `(x, y, q, r)` with explicit fan-in-2 depth,
plus completely unbounded Boolean oracle branching on the chosen limb half (`side`) and `yBits`
low bits of `y`. -/
structure DualLimbExprCircuit (p k : ℕ) where
  side : LimbOracleSide
  yBits : ℕ
  oracleCuts : ℕ
  cuts : Fin oracleCuts → ℕ → (Fin yBits → Bool) → Bool
  branch : (Fin oracleCuts → Bool) → RatExpr4 p

namespace DualLimbExprCircuit

def signature {p k : ℕ} (E : DualLimbExprCircuit p k) (x y : ZMod p) :
    Fin E.oracleCuts → Bool :=
  fun i => E.cuts i (E.side.extract k x) (lsbSig E.yBits y.val)

noncomputable def maxDepth {p k : ℕ} (E : DualLimbExprCircuit p k) : ℕ :=
  Finset.univ.sup fun s : Fin E.oracleCuts → Bool => (E.branch s).depth

noncomputable def toPolyCircuit {p k : ℕ} (E : DualLimbExprCircuit p k) :
    DualLimbHybridCircuit p k where
  side := E.side
  yBits := E.yBits
  oracleCuts := E.oracleCuts
  cuts := E.cuts
  num := fun s => (E.branch s).toRat.1
  den := fun s => (E.branch s).toRat.2

theorem toPolyCircuit_maxDeg_le {p k : ℕ} (E : DualLimbExprCircuit p k) :
    E.toPolyCircuit.maxDeg ≤ 2 ^ E.maxDepth := by
  unfold DualLimbHybridCircuit.maxDeg toPolyCircuit maxDepth
  rw [Finset.sup_le_iff]
  intro s _
  exact le_trans (E.branch s).maxDegree_le_two_pow_depth
    (Nat.pow_le_pow_right (by decide)
      (Finset.le_sup (f := fun b : Fin E.oracleCuts → Bool => (E.branch b).depth)
        (Finset.mem_univ s)))

def evalOpt {p k : ℕ} [Fact p.Prime] (E : DualLimbExprCircuit p k) (x y : ZMod p) :
    Option (ZMod p) :=
  (E.branch (E.signature x y)).evalOpt x y (limbQuot k x) (limbRem k x)

theorem evalOpt_eq_some_toPoly {p k : ℕ} [Fact p.Prime] (E : DualLimbExprCircuit p k)
    {x y val : ZMod p} (h : E.evalOpt x y = some val) :
    E.toPolyCircuit.evalOpt x y = some val := by
  rw [DualLimbHybridCircuit.evalOpt_eq_some_iff]
  exact RatExpr4.evalOpt_eq_div (E.branch (E.signature x y)) x y (limbQuot k x) (limbRem k x) val h

end DualLimbExprCircuit

/-! ### 1C. General Prime-Order `j = 0` Low-`k` & High-`k` Dual-Limb Theorems & `251 / 256` Waist Closure -/

/-- **Master Low-`k` Dual-Limb Theorem on Any Prime-Order `j = 0` Curve:**
For ANY split `k : ℕ` with `H.side = .lowRem` (unbounded `oracleCuts` reading bottom `k` bits of
`x` + `H.yBits` bits of `y`), fixing `(r₀, yBits)` produces `≤ 2^(k + H.yBits)` strips and
linearizes `q = (2^k)⁻¹ (x - r₀)` with ZERO degree inflation! -/
theorem j0_dualLimb_low_bound_sharp {p n k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : DualLimbHybridCircuit p k) (hside : H.side = .lowRem)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 ^ (2 * (k + H.yBits) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (k + H.yBits) ∧
    (n < p → n - 1 ≤ 2 ^ (2 * (k + H.yBits) + 1) * (6 * H.maxDeg + 2) + 2 ^ (k + H.yBits)) := by
  have h2k : ((2 ^ k : ℕ) : ZMod p) ≠ 0 := zmod_two_pow_ne_zero (by omega) k
  let sig : ℕ → Fin (2 ^ k) × (Fin H.yBits → Bool) := fun m =>
    (⟨limbRemNat k (j0PtX G m), limbRemNat_lt_two_pow k (j0PtX G m)⟩,
      lsbSig H.yBits (j0PtY G m).val)
  have hR : ((Finset.Icc 1 (n - 1)).image sig).card ≤ 2 ^ (k + H.yBits) := by
    calc ((Finset.Icc 1 (n - 1)).image sig).card
        ≤ (Finset.univ : Finset (Fin (2 ^ k) × (Fin H.yBits → Bool))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ k * 2 ^ H.yBits := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
      _ = 2 ^ (k + H.yBits) := (pow_add 2 k H.yBits).symm
  let cutOf : Fin (2 ^ k) × (Fin H.yBits → Bool) → (Fin H.oracleCuts → Bool) :=
    fun key i => H.cuts i key.1.val key.2
  let num : Fin (2 ^ k) × (Fin H.yBits → Bool) → MvPolynomial (Fin 2) (ZMod p) :=
    fun key => lowLimbLinearize p k key.1.val (H.num (cutOf key))
  let den : Fin (2 ^ k) × (Fin H.yBits → Bool) → MvPolynomial (Fin 2) (ZMod p) :=
    fun key => lowLimbLinearize p k key.1.val (H.den (cutOf key))
  have hdeg : ∀ key ∈ (Finset.Icc 1 (n - 1)).image sig,
      max (num key).totalDegree (den key).totalDegree ≤ H.maxDeg := by
    intro key _
    exact max_le
      (le_trans (lowLimbLinearize_totalDegree_le p k key.1.val _)
        (le_trans (le_max_left _ _) (H.branch_maxDeg_le (cutOf key))))
      (le_trans (lowLimbLinearize_totalDegree_le p k key.1.val _)
        (le_trans (le_max_right _ _) (H.branch_maxDeg_le (cutOf key))))
  have hmatch : ∀ m : ℕ, 1 ≤ m → m < n → J0RatMatchesAt G (num (sig m)) (den (sig m)) m := by
    intro m hm1 hmn
    have hsig_eq : cutOf (sig m) = H.signature (j0PtX G m) (j0PtY G m) := by
      funext i
      simp [cutOf, sig, DualLimbHybridCircuit.signature, hside, LimbOracleSide.extract]
    have hev := (H.evalOpt_eq_some_iff _ _ _).mp (hH m hm1 hmn)
    unfold J0RatMatchesAt
    dsimp only [num, den]
    rw [eval_lowLimbLinearize h2k rfl, eval_lowLimbLinearize h2k rfl, hsig_eq]
    exact hev
  have hreg := j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig (2 ^ (k + H.yBits)) H.maxDeg hR num den hdeg hmatch
  have hR2 : 2 * (2 ^ (k + H.yBits)) ^ 2 = 2 ^ (2 * (k + H.yBits) + 1) := by
    rw [← pow_mul, mul_comm (k + H.yBits) 2, pow_succ']
  rwa [hR2] at hreg

/-- **Master High-`k` Dual-Limb Theorem on Any Prime-Order `j = 0` Curve (`p ≤ 2^w`, `k ≤ w`):**
For ANY split `k ≤ w` with `H.side = .highQuot` (unbounded `oracleCuts` reading top `w - k` bits
`q₀ = x.val / 2^k` + `H.yBits` bits of `y`), fixing `(q₀, yBits)` produces `≤ 2^(w - k + H.yBits)`
top-prefix intervals and linearizes `r = x - 2^k q₀` with **ZERO degree inflation**! -/
theorem j0_dualLimb_high_bound_sharp {p n w k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hpw : p ≤ 2 ^ w) (hkw : k ≤ w)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : DualLimbHybridCircuit p k) (hside : H.side = .highQuot)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 ^ (2 * ((w - k) + H.yBits) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ ((w - k) + H.yBits) ∧
    (n < p → n - 1 ≤ 2 ^ (2 * ((w - k) + H.yBits) + 1) * (6 * H.maxDeg + 2) +
      2 ^ ((w - k) + H.yBits)) := by
  let sig : ℕ → Fin (2 ^ (w - k)) × (Fin H.yBits → Bool) := fun m =>
    (⟨limbQuotNat k (j0PtX G m), limbQuotNat_lt_two_pow hpw hkw (j0PtX G m)⟩,
      lsbSig H.yBits (j0PtY G m).val)
  have hR : ((Finset.Icc 1 (n - 1)).image sig).card ≤ 2 ^ ((w - k) + H.yBits) := by
    calc ((Finset.Icc 1 (n - 1)).image sig).card
        ≤ (Finset.univ : Finset (Fin (2 ^ (w - k)) × (Fin H.yBits → Bool))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (w - k) * 2 ^ H.yBits := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
      _ = 2 ^ ((w - k) + H.yBits) := (pow_add 2 (w - k) H.yBits).symm
  let cutOf : Fin (2 ^ (w - k)) × (Fin H.yBits → Bool) → (Fin H.oracleCuts → Bool) :=
    fun key i => H.cuts i key.1.val key.2
  let num : Fin (2 ^ (w - k)) × (Fin H.yBits → Bool) → MvPolynomial (Fin 2) (ZMod p) :=
    fun key => highLimbLinearize p k key.1.val (H.num (cutOf key))
  let den : Fin (2 ^ (w - k)) × (Fin H.yBits → Bool) → MvPolynomial (Fin 2) (ZMod p) :=
    fun key => highLimbLinearize p k key.1.val (H.den (cutOf key))
  have hdeg : ∀ key ∈ (Finset.Icc 1 (n - 1)).image sig,
      max (num key).totalDegree (den key).totalDegree ≤ H.maxDeg := by
    intro key _
    exact max_le
      (le_trans (highLimbLinearize_totalDegree_le p k key.1.val _)
        (le_trans (le_max_left _ _) (H.branch_maxDeg_le (cutOf key))))
      (le_trans (highLimbLinearize_totalDegree_le p k key.1.val _)
        (le_trans (le_max_right _ _) (H.branch_maxDeg_le (cutOf key))))
  have hmatch : ∀ m : ℕ, 1 ≤ m → m < n → J0RatMatchesAt G (num (sig m)) (den (sig m)) m := by
    intro m hm1 hmn
    have hsig_eq : cutOf (sig m) = H.signature (j0PtX G m) (j0PtY G m) := by
      funext i
      simp [cutOf, sig, DualLimbHybridCircuit.signature, hside, LimbOracleSide.extract]
    have hev := (H.evalOpt_eq_some_iff _ _ _).mp (hH m hm1 hmn)
    unfold J0RatMatchesAt
    dsimp only [num, den]
    rw [eval_highLimbLinearize rfl, eval_highLimbLinearize rfl, hsig_eq]
    exact hev
  have hreg := j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig (2 ^ ((w - k) + H.yBits)) H.maxDeg hR num den hdeg hmatch
  have hR2 : 2 * (2 ^ ((w - k) + H.yBits)) ^ 2 = 2 ^ (2 * ((w - k) + H.yBits) + 1) := by
    rw [← pow_mul, mul_comm ((w - k) + H.yBits) 2, pow_succ']
  rwa [hR2] at hreg

/-- Helper extracting `2 ^ (252 - 2 * s) < D` and `5 ≤ D` on `secp256k1` from any `s ≤ 125`
full-region bound `n - 1 ≤ 2^(2s + 1) (6D + 2) + 2^s`. -/
private theorem secp256k1_pow_deg_floor_of_exp_bound {s D : ℕ} (hs : s ≤ 125)
    (hb : Secp256k1.n - 1 ≤ 2 ^ (2 * s + 1) * (6 * D + 2) + 2 ^ s) :
    2 ^ (252 - 2 * s) < D ∧ 5 ≤ D := by
  have hR_le : 2 ^ s ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hs
  have hR2 : 2 * (2 ^ s) ^ 2 = 2 ^ (2 * s + 1) := by
    rw [← pow_mul, mul_comm s 2, pow_succ']
  have hb' : Secp256k1.n - 1 ≤ 2 * (2 ^ s) ^ 2 * (6 * D + 2) + 2 ^ s := by rwa [hR2]
  have hprod := secp256k1_deg_floor_of_full_region_bound hR_le hb'
  have hgt : 2 ^ (252 - 2 * s) < D := by
    by_contra hle; push Not at hle
    have hmul : (2 ^ s) ^ 2 * D ≤ 2 ^ 252 := by
      calc (2 ^ s) ^ 2 * D
          ≤ (2 ^ s) ^ 2 * 2 ^ (252 - 2 * s) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ (2 * s) * 2 ^ (252 - 2 * s) := by rw [← pow_mul, mul_comm s 2]
        _ = 2 ^ (2 * s + (252 - 2 * s)) := (pow_add 2 _ _).symm
        _ = 2 ^ 252 := by congr 1; omega
    omega
  have h5 : 5 ≤ D := by
    have h4 : 4 ≤ 2 ^ (252 - 2 * s) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (252 - 2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hgt, h5⟩

/-- Helper extracting `2 ^ (380 - 2 * s) < D` and `5 ≤ D` on any `secp384k1` candidate from any
`s ≤ 189` full-region bound `c.n - 1 ≤ 2^(2s + 1) (6D + 2) + 3 * 2^s`. -/
private theorem secp384k1_pow_deg_floor_of_exp_bound
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    {s D : ℕ} (hs : s ≤ 189)
    (hb : c.n - 1 ≤ 2 ^ (2 * s + 1) * (6 * D + 2) + 3 * 2 ^ s) :
    2 ^ (380 - 2 * s) < D ∧ 5 ≤ D := by
  have hR_le : 2 ^ s ≤ 2 ^ 189 := Nat.pow_le_pow_right (by decide) hs
  have hR2 : 2 * (2 ^ s) ^ 2 = 2 ^ (2 * s + 1) := by
    rw [← pow_mul, mul_comm s 2, pow_succ']
  have hb' : c.n - 1 ≤ 2 * (2 ^ s) ^ 2 * (6 * D + 2) + 3 * 2 ^ s := by rwa [hR2]
  have hprod := secp384k1_deg_floor_of_full_region_bound c hc hR_le hb'
  have hgt : 2 ^ (380 - 2 * s) < D := by
    by_contra hle; push Not at hle
    have hmul : (2 ^ s) ^ 2 * D ≤ 2 ^ 380 := by
      calc (2 ^ s) ^ 2 * D
          ≤ (2 ^ s) ^ 2 * 2 ^ (380 - 2 * s) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ (2 * s) * 2 ^ (380 - 2 * s) := by rw [← pow_mul, mul_comm s 2]
        _ = 2 ^ (2 * s + (380 - 2 * s)) := (pow_add 2 _ _).symm
        _ = 2 ^ 380 := by congr 1; omega
    omega
  have h5 : 5 ≤ D := by
    have h4 : 4 ≤ 2 ^ (380 - 2 * s) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (380 - 2 * s) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hgt, h5⟩

/-- **Bitcoin `secp256k1` Low-`k` Dual-Limb Degree Floor (`k + H.yBits ≤ 125`):**
For EVERY `k ≤ 125` (with `yBits = 0`, or any `k + H.yBits ≤ 125`) and unbounded `oracleCuts`
reading the bottom `k` bits `r = x mod 2^k`, **`2 ^ (252 - 2 * (k + H.yBits)) < H.maxDeg`** and
**`5 ≤ H.maxDeg`**! -/
theorem secp256k1_dualLimb_low_deg_floor {k : ℕ}
    (H : DualLimbHybridCircuit Secp256k1.p k) (hside : H.side = .lowRem)
    (hk : k + H.yBits ≤ 125)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤ 2 ^ (2 * (k + H.yBits) + 1) * (6 * H.maxDeg + 2) + 2 ^ (k + H.yBits) ∧
    2 ^ (252 - 2 * (k + H.yBits)) < H.maxDeg ∧
    5 ≤ H.maxDeg := by
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_dualLimb_low_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) H hside hH').2 (by decide)
  obtain ⟨hgt, h5⟩ := secp256k1_pow_deg_floor_of_exp_bound hk hb
  exact ⟨hb, hgt, h5⟩

/-- **Bitcoin `secp256k1` Low-`k` Dual-Limb Arithmetic Depth Floor (`k + E.yBits ≤ 125`):**
**`253 - 2 * (k + E.yBits) ≤ E.maxDepth`** and **`3 ≤ E.maxDepth`**! -/
theorem secp256k1_dualLimb_low_depth_floor {k : ℕ}
    (E : DualLimbExprCircuit Secp256k1.p k) (hside : E.side = .lowRem)
    (hk : k + E.yBits ≤ 125)
    (hE : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    253 - 2 * (k + E.yBits) ≤ E.maxDepth ∧ 3 ≤ E.maxDepth := by
  have hdeg : 2 ^ (252 - 2 * (k + E.yBits)) < E.toPolyCircuit.maxDeg :=
    (secp256k1_dualLimb_low_deg_floor E.toPolyCircuit hside hk
      (fun m hm1 hmn => E.evalOpt_eq_some_toPoly (hE m hm1 hmn))).2.1
  have hle := E.toPolyCircuit_maxDeg_le
  have hd : 253 - 2 * (k + E.yBits) ≤ E.maxDepth := by
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ E.maxDepth ≤ 2 ^ (252 - 2 * (k + E.yBits)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hd, by omega⟩

/-- **Bitcoin `secp256k1` High-`k` Dual-Limb Degree Floor (`131 ≤ k ≤ 256`):**
Because `Secp256k1.p < 2 ^ 256`, fixing the top `256 - k` bits `q = ⌊x / 2^k⌋` creates at most
`2 ^ (256 - k)` intervals on which `r = x - 2^k q` is exact degree `1` — forcing
**`2 ^ (2 * k - 260) < H.maxDeg`** and **`5 ≤ H.maxDeg`** for EVERY `131 ≤ k ≤ 256` (even with
unbounded Boolean oracle branching on the top `256 - k` bits)! -/
theorem secp256k1_dualLimb_high_deg_floor {k : ℕ} (hk_le : k ≤ 256)
    (H : DualLimbHybridCircuit Secp256k1.p k) (hside : H.side = .highQuot)
    (hk : (256 - k) + H.yBits ≤ 125)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤
      2 ^ (2 * ((256 - k) + H.yBits) + 1) * (6 * H.maxDeg + 2) + 2 ^ ((256 - k) + H.yBits) ∧
    2 ^ (2 * k - 260 - 2 * H.yBits) < H.maxDeg ∧
    5 ≤ H.maxDeg := by
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_dualLimb_high_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (w := 256)
    (b := 7) (G := Secp256k1.G) (by decide) (by decide) hk_le secp256k1_b7_ne_zero
    Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide)
    H hside hH').2 (by decide)
  obtain ⟨hgt, h5⟩ := secp256k1_pow_deg_floor_of_exp_bound hk hb
  have hexp : 252 - 2 * ((256 - k) + H.yBits) = 2 * k - 260 - 2 * H.yBits := by omega
  rw [hexp] at hgt
  exact ⟨hb, hgt, h5⟩

/-- **Bitcoin `secp256k1` High-`k` Dual-Limb Arithmetic Depth Floor (`131 ≤ k ≤ 256`):**
**`2 * k - 259 - 2 * E.yBits ≤ E.maxDepth`** and **`3 ≤ E.maxDepth`**! -/
theorem secp256k1_dualLimb_high_depth_floor {k : ℕ} (hk_le : k ≤ 256)
    (E : DualLimbExprCircuit Secp256k1.p k) (hside : E.side = .highQuot)
    (hk : (256 - k) + E.yBits ≤ 125)
    (hE : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 * k - 259 - 2 * E.yBits ≤ E.maxDepth ∧ 3 ≤ E.maxDepth := by
  have hdeg : 2 ^ (2 * k - 260 - 2 * E.yBits) < E.toPolyCircuit.maxDeg :=
    (secp256k1_dualLimb_high_deg_floor hk_le E.toPolyCircuit hside hk
      (fun m hm1 hmn => E.evalOpt_eq_some_toPoly (hE m hm1 hmn))).2.1
  have hle := E.toPolyCircuit_maxDeg_le
  have hd : 2 * k - 259 - 2 * E.yBits ≤ E.maxDepth := by
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ E.maxDepth ≤ 2 ^ (2 * k - 260 - 2 * E.yBits) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hd, by omega⟩

/-- **Concrete High-`k` Bitcoin `secp256k1` Milestones (`k = 131, 160, 200, 250, 256`):**
* `k = 131`: **`5 ≤ D`**, **`3 ≤ depth`**;
* `k = 160`: **`2 ^ 60 < D`**, **`61 ≤ depth`**;
* `k = 200`: **`2 ^ 140 < D`**, **`141 ≤ depth`**;
* `k = 250`: **`2 ^ 240 < D`**, **`241 ≤ depth`**;
* `k = 256`: **`2 ^ 252 < D`**, **`253 ≤ depth`**! -/
theorem secp256k1_dualLimb_high_milestones :
    (∀ H : DualLimbHybridCircuit Secp256k1.p 131, H.side = .highQuot → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg) ∧
    (∀ H : DualLimbHybridCircuit Secp256k1.p 160, H.side = .highQuot → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 60 < H.maxDeg) ∧
    (∀ H : DualLimbHybridCircuit Secp256k1.p 200, H.side = .highQuot → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 140 < H.maxDeg) ∧
    (∀ E : DualLimbExprCircuit Secp256k1.p 200, E.side = .highQuot → E.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      141 ≤ E.maxDepth) ∧
    (∀ H : DualLimbHybridCircuit Secp256k1.p 250, H.side = .highQuot → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 240 < H.maxDeg) ∧
    (∀ E : DualLimbExprCircuit Secp256k1.p 250, E.side = .highQuot → E.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      241 ≤ E.maxDepth) ∧
    (∀ H : DualLimbHybridCircuit Secp256k1.p 256, H.side = .highQuot → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < H.maxDeg) := by
  refine ⟨fun H hs hy hH => ?_, fun H hs hy hH => ?_, fun H hs hy hH => ?_,
    fun E hs hy hE => ?_, fun H hs hy hH => ?_, fun E hs hy hE => ?_, fun H hs hy hH => ?_⟩
  · exact (secp256k1_dualLimb_high_deg_floor (by decide) H hs (by omega) hH).2.2
  · simpa [hy] using (secp256k1_dualLimb_high_deg_floor (by decide) H hs (by omega) hH).2.1
  · simpa [hy] using (secp256k1_dualLimb_high_deg_floor (by decide) H hs (by omega) hH).2.1
  · simpa [hy] using (secp256k1_dualLimb_high_depth_floor (by decide) E hs (by omega) hE).1
  · simpa [hy] using (secp256k1_dualLimb_high_deg_floor (by decide) H hs (by omega) hH).2.1
  · simpa [hy] using (secp256k1_dualLimb_high_depth_floor (by decide) E hs (by omega) hE).1
  · simpa [hy] using (secp256k1_dualLimb_high_deg_floor (by decide) H hs (by omega) hH).2.1

/-- Exact algebraic count of `{k : Fin w | min k.val (w - k.val) ≤ m}` (`= 2 * m + 1`) and
`{k : Fin (w + 1) | min k.val (w - k.val) ≤ m}` (`= 2 * m + 2`) whenever `2 * m + 1 ≤ w`. -/
private theorem fin_filter_min_le_card {w m : ℕ} (hm : 2 * m + 1 ≤ w) :
    ((Finset.univ : Finset (Fin w)).filter fun k => min k.val (w - k.val) ≤ m).card = 2 * m + 1 ∧
    ((Finset.univ : Finset (Fin (w + 1))).filter fun k => min k.val (w - k.val) ≤ m).card =
      2 * m + 2 := by
  have hA : ∀ (n : ℕ), m < n →
      ((Finset.univ : Finset (Fin n)).filter fun k => k.val ≤ m).card = m + 1 := by
    intro n hmn
    have heq : ((Finset.univ : Finset (Fin n)).filter fun k => k.val ≤ m) =
        (Finset.range (m + 1)).attach.image fun j => ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      constructor
      · intro hk; exact ⟨k.val, Finset.mem_range.mpr (by omega), rfl⟩
      · rintro ⟨j, hj, hjk⟩
        have hlt := Finset.mem_range.mp hj
        have hval := congrArg Fin.val hjk
        dsimp only at hval
        omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      apply Subtype.ext
      exact congrArg Fin.val hab
  have hB1 : ((Finset.univ : Finset (Fin w)).filter fun k => w - m ≤ k.val).card = m := by
    have heq : ((Finset.univ : Finset (Fin w)).filter fun k => w - m ≤ k.val) =
        (Finset.range m).attach.image fun j => ⟨w - m + j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      constructor
      · intro hk
        refine ⟨k.val - (w - m), Finset.mem_range.mpr (by have := k.isLt; omega), ?_⟩
        apply Fin.ext; dsimp only; omega
      · rintro ⟨j, hj, hjk⟩
        have hlt := Finset.mem_range.mp hj
        have hval := congrArg Fin.val hjk
        dsimp only at hval
        omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      apply Subtype.ext
      have hval := congrArg Fin.val hab
      dsimp only at hval
      omega
  have hB2 : ((Finset.univ : Finset (Fin (w + 1))).filter fun k => w - m ≤ k.val).card = m + 1 := by
    have heq : ((Finset.univ : Finset (Fin (w + 1))).filter fun k => w - m ≤ k.val) =
        (Finset.range (m + 1)).attach.image fun j =>
          ⟨w - m + j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists]
      constructor
      · intro hk
        refine ⟨k.val - (w - m), Finset.mem_range.mpr (by have := k.isLt; omega), ?_⟩
        apply Fin.ext; dsimp only; omega
      · rintro ⟨j, hj, hjk⟩
        have hlt := Finset.mem_range.mp hj
        have hval := congrArg Fin.val hjk
        dsimp only at hval
        omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      apply Subtype.ext
      have hval := congrArg Fin.val hab
      dsimp only at hval
      omega
  constructor
  · have hunion : ((Finset.univ : Finset (Fin w)).filter fun k => min k.val (w - k.val) ≤ m) =
        ((Finset.univ : Finset (Fin w)).filter fun k => k.val ≤ m) ∪
        ((Finset.univ : Finset (Fin w)).filter fun k => w - m ≤ k.val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have := k.isLt; omega
    have hdisj : Disjoint ((Finset.univ : Finset (Fin w)).filter fun k => k.val ≤ m)
        ((Finset.univ : Finset (Fin w)).filter fun k => w - m ≤ k.val) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hA w (by omega), hB1]; omega
  · have hunion : ((Finset.univ : Finset (Fin (w + 1))).filter fun k => min k.val (w - k.val) ≤ m) =
        ((Finset.univ : Finset (Fin (w + 1))).filter fun k => k.val ≤ m) ∪
        ((Finset.univ : Finset (Fin (w + 1))).filter fun k => w - m ≤ k.val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have := k.isLt; omega
    have hdisj : Disjoint ((Finset.univ : Finset (Fin (w + 1))).filter fun k => k.val ≤ m)
        ((Finset.univ : Finset (Fin (w + 1))).filter fun k => w - m ≤ k.val) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hA (w + 1) (by omega), hB2]; omega

/-- **Unified 251-of-256 Waist Theorem on Bitcoin's `secp256k1`
(`secp256k1_dualLimb_251_of_256_closed`):**
1. Exactly **`251` of the `256`** split positions `k ∈ Fin 256` (and **`252` of the `257`** in
   `Fin 257` — literally EVERY `k` outside the 5-bit middle waist `{126, 127, 128, 129, 130}`!)
   satisfy `min k (256 - k) ≤ 125`;
2. For EVERY such `k : Fin 257`, every exact `DualLimbHybridCircuit Secp256k1.p k.val` with
   shorter-half Boolean oracle (`H.side = shorterLimbSide 256 k.val`, `H.yBits = 0`, arbitrary
   unbounded `oracleCuts`) forces:
   * **`2 ^ (252 - 2 * min k.val (256 - k.val)) < H.maxDeg`** AND **`5 ≤ H.maxDeg`**!
3. And every exact `DualLimbExprCircuit Secp256k1.p k.val` forces:
   * **`253 - 2 * min k.val (256 - k.val) ≤ E.maxDepth`** AND **`3 ≤ E.maxDepth`**! -/
theorem secp256k1_dualLimb_251_of_256_closed :
    ((Finset.univ : Finset (Fin 256)).filter fun k => min k.val (256 - k.val) ≤ 125).card = 251 ∧
    ((Finset.univ : Finset (Fin 257)).filter fun k => min k.val (256 - k.val) ≤ 125).card = 252 ∧
    (∀ k : Fin 257, k.val ∉ ({126, 127, 128, 129, 130} : Finset ℕ) ↔
      min k.val (256 - k.val) ≤ 125) ∧
    (∀ k : Fin 257, k.val ∉ ({126, 127, 128, 129, 130} : Finset ℕ) →
      ∀ H : DualLimbHybridCircuit Secp256k1.p k.val,
        H.side = shorterLimbSide 256 k.val → H.yBits = 0 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ (252 - 2 * min k.val (256 - k.val)) < H.maxDeg ∧ 5 ≤ H.maxDeg) ∧
    (∀ k : Fin 257, k.val ∉ ({126, 127, 128, 129, 130} : Finset ℕ) →
      ∀ E : DualLimbExprCircuit Secp256k1.p k.val,
        E.side = shorterLimbSide 256 k.val → E.yBits = 0 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        253 - 2 * min k.val (256 - k.val) ≤ E.maxDepth ∧ 3 ≤ E.maxDepth) := by
  have hiff : ∀ k : Fin 257,
      k.val ∉ ({126, 127, 128, 129, 130} : Finset ℕ) ↔ min k.val (256 - k.val) ≤ 125 := by
    intro k
    have hlt := k.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcards := fin_filter_min_le_card (w := 256) (m := 125) (by decide)
  refine ⟨hcards.1, hcards.2, hiff, ?_, ?_⟩
  · intro k hk H hside hy hH
    have hmin : min k.val (256 - k.val) ≤ 125 := (hiff k).mp hk
    by_cases hlow : k.val ≤ 256 - k.val
    · have hs : H.side = .lowRem := by simp [hside, shorterLimbSide, hlow]
      have hk125 : k.val + H.yBits ≤ 125 := by omega
      have hfl := secp256k1_dualLimb_low_deg_floor H hs hk125 hH
      have hmin_eq : min k.val (256 - k.val) = k.val := Nat.min_eq_left hlow
      rw [hmin_eq]
      exact ⟨by simpa [hy] using hfl.2.1, hfl.2.2⟩
    · have hs : H.side = .highQuot := by simp [hside, shorterLimbSide, hlow]
      have hkle : k.val ≤ 256 := by omega
      have hk125 : (256 - k.val) + H.yBits ≤ 125 := by omega
      have hfl := secp256k1_dualLimb_high_deg_floor hkle H hs hk125 hH
      have hmin_eq : min k.val (256 - k.val) = 256 - k.val := Nat.min_eq_right (by omega)
      have hexp : 252 - 2 * min k.val (256 - k.val) = 2 * k.val - 260 - 2 * H.yBits := by omega
      rw [hexp]
      exact ⟨hfl.2.1, hfl.2.2⟩
  · intro k hk E hside hy hE
    have hmin : min k.val (256 - k.val) ≤ 125 := (hiff k).mp hk
    by_cases hlow : k.val ≤ 256 - k.val
    · have hs : E.side = .lowRem := by simp [hside, shorterLimbSide, hlow]
      have hk125 : k.val + E.yBits ≤ 125 := by omega
      have hfl := secp256k1_dualLimb_low_depth_floor E hs hk125 hE
      have hmin_eq : min k.val (256 - k.val) = k.val := Nat.min_eq_left hlow
      rw [hmin_eq]
      exact ⟨by simpa [hy] using hfl.1, hfl.2⟩
    · have hs : E.side = .highQuot := by simp [hside, shorterLimbSide, hlow]
      have hkle : k.val ≤ 256 := by omega
      have hk125 : (256 - k.val) + E.yBits ≤ 125 := by omega
      have hfl := secp256k1_dualLimb_high_depth_floor hkle E hs hk125 hE
      have hmin_eq : min k.val (256 - k.val) = 256 - k.val := Nat.min_eq_right (by omega)
      have hexp : 253 - 2 * min k.val (256 - k.val) = 2 * k.val - 259 - 2 * E.yBits := by omega
      rw [hexp]
      exact ⟨hfl.1, hfl.2⟩

/-- **All Five 384-Bit `secp384k1` Low-`k` Dual-Limb Floor (`k + H.yBits ≤ 189`):** -/
theorem secp384k1_dualLimb_low_deg_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {k : ℕ} (H : DualLimbHybridCircuit c.p k) (hside : H.side = .lowRem)
    (hk : k + H.yBits ≤ 189)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    2 ^ (380 - 2 * (k + H.yBits)) < H.maxDeg ∧ 5 ≤ H.maxDeg := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_dualLimb_low_bound_sharp (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
    (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2
    H hside hH).1
  exact secp384k1_pow_deg_floor_of_exp_bound c hc hk hb

/-- **All Five 384-Bit `secp384k1` High-`k` Dual-Limb Floor (`195 ≤ k ≤ 384`):**
Across ALL FIVE candidates (`c.p < 2 ^ 384`), **`2 ^ (2 * k - 388 - 2 * H.yBits) < H.maxDeg`**
and **`5 ≤ H.maxDeg`**! -/
theorem secp384k1_dualLimb_high_deg_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {k : ℕ} (hk_le : k ≤ 384)
    (H : DualLimbHybridCircuit c.p k) (hside : H.side = .highQuot)
    (hk : (384 - k) + H.yBits ≤ 189)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    2 ^ (2 * k - 388 - 2 * H.yBits) < H.maxDeg ∧ 5 ≤ H.maxDeg := by
  have hp384 : c.p ≤ 2 ^ 384 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_dualLimb_high_bound_sharp (p := c.p) (n := c.n) (w := 384)
    (b := (c.b : ZMod c.p)) (G := G) hparams.1 hp384 hk_le hb_ne hn hparams.2.2.1 hord
    hparams.2.2.2.1 hparams.2.2.2.2 H hside hH).1
  obtain ⟨hgt, h5⟩ := secp384k1_pow_deg_floor_of_exp_bound c hc hk hb
  have hexp : 380 - 2 * ((384 - k) + H.yBits) = 2 * k - 388 - 2 * H.yBits := by omega
  rw [hexp] at hgt
  exact ⟨hgt, h5⟩

/-- **Unified 379-of-384 Waist Theorem Across ALL FIVE 384-Bit `secp384k1` Candidates
(`secp384k1_dualLimb_379_of_384_closed`):**
Closes **379 of 384** split positions in `Fin 384` (and **380 of 385** in `Fin 385` — EVERY `k`
outside the 5-bit middle waist `{190, 191, 192, 193, 194}`!), proving
`2 ^ (380 - 2 * min k (384 - k)) < H.maxDeg`, `5 ≤ H.maxDeg`, and
`381 - 2 * min k (384 - k) ≤ E.maxDepth`! -/
theorem secp384k1_dualLimb_379_of_384_closed
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    ((Finset.univ : Finset (Fin 384)).filter fun k => min k.val (384 - k.val) ≤ 189).card = 379 ∧
    ((Finset.univ : Finset (Fin 385)).filter fun k => min k.val (384 - k.val) ≤ 189).card = 380 ∧
    (∀ k : Fin 385, k.val ∉ ({190, 191, 192, 193, 194} : Finset ℕ) ↔
      min k.val (384 - k.val) ≤ 189) ∧
    (∀ k : Fin 385, k.val ∉ ({190, 191, 192, 193, 194} : Finset ℕ) →
      ∀ H : DualLimbHybridCircuit c.p k.val,
        H.side = shorterLimbSide 384 k.val → H.yBits = 0 →
        (∀ m, 1 ≤ m → m < c.n →
          H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
            (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
        2 ^ (380 - 2 * min k.val (384 - k.val)) < H.maxDeg ∧ 5 ≤ H.maxDeg) ∧
    (∀ k : Fin 385, k.val ∉ ({190, 191, 192, 193, 194} : Finset ℕ) →
      ∀ E : DualLimbExprCircuit c.p k.val,
        E.side = shorterLimbSide 384 k.val → E.yBits = 0 →
        (∀ m, 1 ≤ m → m < c.n →
          E.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
            (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
        381 - 2 * min k.val (384 - k.val) ≤ E.maxDepth ∧ 3 ≤ E.maxDepth) := by
  have hiff : ∀ k : Fin 385,
      k.val ∉ ({190, 191, 192, 193, 194} : Finset ℕ) ↔ min k.val (384 - k.val) ≤ 189 := by
    intro k
    have hlt := k.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdegAll : ∀ k : Fin 385, k.val ∉ ({190, 191, 192, 193, 194} : Finset ℕ) →
      ∀ H : DualLimbHybridCircuit c.p k.val,
        H.side = shorterLimbSide 384 k.val → H.yBits = 0 →
        (∀ m, 1 ≤ m → m < c.n →
          H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
            (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
        2 ^ (380 - 2 * min k.val (384 - k.val)) < H.maxDeg ∧ 5 ≤ H.maxDeg := by
    intro k hk H hside hy hH
    have hmin : min k.val (384 - k.val) ≤ 189 := (hiff k).mp hk
    by_cases hlow : k.val ≤ 384 - k.val
    · have hs : H.side = .lowRem := by simp [hside, shorterLimbSide, hlow]
      have hk189 : k.val + H.yBits ≤ 189 := by omega
      have hfl := secp384k1_dualLimb_low_deg_floor c hc hn G hG_ne hG_ord H hs hk189 hH
      have hmin_eq : min k.val (384 - k.val) = k.val := Nat.min_eq_left hlow
      rw [hmin_eq]
      exact ⟨by simpa [hy] using hfl.1, hfl.2⟩
    · have hs : H.side = .highQuot := by simp [hside, shorterLimbSide, hlow]
      have hkle : k.val ≤ 384 := by omega
      have hk189 : (384 - k.val) + H.yBits ≤ 189 := by omega
      have hfl := secp384k1_dualLimb_high_deg_floor c hc hn G hG_ne hG_ord hkle H hs hk189 hH
      have hmin_eq : min k.val (384 - k.val) = 384 - k.val := Nat.min_eq_right (by omega)
      have hexp : 380 - 2 * min k.val (384 - k.val) = 2 * k.val - 388 - 2 * H.yBits := by omega
      rw [hexp]
      exact hfl
  have hcards384 := fin_filter_min_le_card (w := 384) (m := 189) (by decide)
  refine ⟨hcards384.1, hcards384.2, hiff, hdegAll, fun k hk E hside hy hE => ?_⟩
  have hmin : min k.val (384 - k.val) ≤ 189 := (hiff k).mp hk
  have hgt := (hdegAll k hk E.toPolyCircuit hside hy
    (fun m hm1 hmn => E.evalOpt_eq_some_toPoly (hE m hm1 hmn))).1
  have hle := E.toPolyCircuit_maxDeg_le
  have hd : 381 - 2 * min k.val (384 - k.val) ≤ E.maxDepth := by
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ E.maxDepth ≤ 2 ^ (380 - 2 * min k.val (384 - k.val)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hd, by omega⟩

end Pillar1DualLimbBridge

/-! ## Section 2 (Pillar 2): Multi-Limb Word-Split Hybrids (4×64-Bit CPU Limbs) & Shared-Wire Cross-Strip Circuits Past `B = 2^{128}` -/

section Pillar2MultiLimbAndSharedWire

/-! ### 2A. Three-Limb Outer-Split Linearization (`TriLimbHybridCircuit`) & 4×64-Bit CPU Limb Bounds -/

/-- Bottom limb `r_lo = x.val % 2^{k₁}` in a 3-limb split `x = 2^{k₂} q_hi + 2^{k₁} m_mid + r_lo`. -/
def triLimbLoNat {p : ℕ} (k₁ : ℕ) (x : ZMod p) : ℕ :=
  x.val % 2 ^ k₁

/-- Middle limb `m_mid = (x.val / 2^{k₁}) % 2^{k₂ - k₁}` in a 3-limb split. -/
def triLimbMidNat {p : ℕ} (k₁ k₂ : ℕ) (x : ZMod p) : ℕ :=
  (x.val / 2 ^ k₁) % 2 ^ (k₂ - k₁)

/-- Top limb `q_hi = x.val / 2^{k₂}` in a 3-limb split. -/
def triLimbHiNat {p : ℕ} (k₂ : ℕ) (x : ZMod p) : ℕ :=
  x.val / 2 ^ k₂

/-- Exact 3-limb Euclidean decomposition in `ℕ`:
`2^{k₂} * (x / 2^{k₂}) + 2^{k₁} * ((x / 2^{k₁}) % 2^{k₂ - k₁}) + x % 2^{k₁} = x`. -/
theorem triLimb_nat_decomp {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    2 ^ k₂ * (n / 2 ^ k₂) + 2 ^ k₁ * ((n / 2 ^ k₁) % 2 ^ (k₂ - k₁)) + n % 2 ^ k₁ = n := by
  have hpow : 2 ^ k₂ = 2 ^ k₁ * 2 ^ (k₂ - k₁) := by
    rw [← pow_add]
    exact congrArg (2 ^ ·) (by omega)
  have hdiv : n / 2 ^ k₂ = (n / 2 ^ k₁) / 2 ^ (k₂ - k₁) := by
    rw [hpow, Nat.div_div_eq_div_mul]
  have hmid := Nat.div_add_mod (n / 2 ^ k₁) (2 ^ (k₂ - k₁))
  have hlo := Nat.div_add_mod n (2 ^ k₁)
  calc 2 ^ k₂ * (n / 2 ^ k₂) + 2 ^ k₁ * ((n / 2 ^ k₁) % 2 ^ (k₂ - k₁)) + n % 2 ^ k₁
      = 2 ^ k₁ * (2 ^ (k₂ - k₁) * ((n / 2 ^ k₁) / 2 ^ (k₂ - k₁)) +
          (n / 2 ^ k₁) % 2 ^ (k₂ - k₁)) + n % 2 ^ k₁ := by rw [hdiv, hpow]; ring
    _ = 2 ^ k₁ * (n / 2 ^ k₁) + n % 2 ^ k₁ := by rw [hmid]
    _ = n := hlo

/-- Exact 3-limb linearization of the middle limb in `ZMod p` when both outer limbs `(q_hi, r_lo)`
are fixed: `m_mid = (2^{k₁})⁻¹ * (x - 2^{k₂} q₀ - r₀)`! -/
theorem triLimbMid_eq_linear {p : ℕ} [Fact p.Prime] {k₁ k₂ q₀ r₀ : ℕ} (hk : k₁ ≤ k₂)
    (h2k1 : ((2 ^ k₁ : ℕ) : ZMod p) ≠ 0) {x : ZMod p}
    (hq : triLimbHiNat k₂ x = q₀) (hr : triLimbLoNat k₁ x = r₀) :
    (triLimbMidNat k₁ k₂ x : ZMod p) =
      ((2 ^ k₁ : ℕ) : ZMod p)⁻¹ * (x - ((2 ^ k₂ * q₀ + r₀ : ℕ) : ZMod p)) := by
  have hnat := triLimb_nat_decomp hk x.val
  have hcast : ((2 ^ k₂ * (x.val / 2 ^ k₂) + 2 ^ k₁ * ((x.val / 2 ^ k₁) % 2 ^ (k₂ - k₁)) +
      x.val % 2 ^ k₁ : ℕ) : ZMod p) = x := by
    rw [hnat, ZMod.natCast_zmod_val]
  unfold triLimbHiNat at hq
  unfold triLimbLoNat at hr
  unfold triLimbMidNat
  rw [hq, hr] at hcast
  push_cast at hcast h2k1 ⊢
  have hmul : (2 : ZMod p) ^ k₁ * (((x.val / 2 ^ k₁) % 2 ^ (k₂ - k₁) : ℕ) : ZMod p) =
      x - ((2 : ZMod p) ^ k₂ * (q₀ : ZMod p) + (r₀ : ZMod p)) := by
    linear_combination hcast
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ h2k1, one_mul]

/-- **Zero-Degree-Inflation 5-Variable Linearization (`triLimbLinearize p k₁ k₂ q₀ r₀`):**
Substitutes `(X, Y, Q_hi, M_mid, R_lo) ↦ (X, Y, q₀, (2^{k₁})⁻¹(X - (2^{k₂} q₀ + r₀)), r₀)`! -/
noncomputable def triLimbLinearize (p k₁ k₂ q₀ r₀ : ℕ) :
    MvPolynomial (Fin 5) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0,
      MvPolynomial.X 1,
      MvPolynomial.C (q₀ : ZMod p),
      MvPolynomial.C (((2 ^ k₁ : ℕ) : ZMod p)⁻¹) *
        (MvPolynomial.X 0 - MvPolynomial.C ((2 ^ k₂ * q₀ + r₀ : ℕ) : ZMod p)),
      MvPolynomial.C (r₀ : ZMod p)]

theorem triLimbLinearize_totalDegree_le (p k₁ k₂ q₀ r₀ : ℕ) (P : MvPolynomial (Fin 5) (ZMod p)) :
    (triLimbLinearize p k₁ k₂ q₀ r₀ P).totalDegree ≤ P.totalDegree := by
  apply mvpoly_aeval_linear_totalDegree_le
  intro i
  fin_cases i
  · exact mvpoly2_totalDegree_X_le 0
  · exact mvpoly2_totalDegree_X_le 1
  · change (MvPolynomial.C (q₀ : ZMod p) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1
  · change (MvPolynomial.C (((2 ^ k₁ : ℕ) : ZMod p)⁻¹) *
        (MvPolynomial.X 0 - MvPolynomial.C ((2 ^ k₂ * q₀ + r₀ : ℕ) : ZMod p)) :
        MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le (mvpoly2_totalDegree_X_le 0) (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
  · change (MvPolynomial.C (r₀ : ZMod p) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1

theorem eval_triLimbLinearize {p : ℕ} [Fact p.Prime] {k₁ k₂ q₀ r₀ : ℕ} (hk : k₁ ≤ k₂)
    (h2k1 : ((2 ^ k₁ : ℕ) : ZMod p) ≠ 0) {x y : ZMod p}
    (hq : triLimbHiNat k₂ x = q₀) (hr : triLimbLoNat k₁ x = r₀)
    (P : MvPolynomial (Fin 5) (ZMod p)) :
    MvPolynomial.eval ![x, y] (triLimbLinearize p k₁ k₂ q₀ r₀ P) =
      MvPolynomial.eval
        ![x, y, (triLimbHiNat k₂ x : ZMod p), (triLimbMidNat k₁ k₂ x : ZMod p),
          (triLimbLoNat k₁ x : ZMod p)] P := by
  have hmid := triLimbMid_eq_linear hk h2k1 hq hr
  induction P using MvPolynomial.induction_on with
  | C c => simp [triLimbLinearize]
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    fin_cases i <;> simp [triLimbLinearize, hq, hmid, hr]

/-- **Three-Limb Outer-Split Hybrid Circuit (`TriLimbHybridCircuit p k₁ k₂`):**
Splits `x = 2^{k₂} q_hi + 2^{k₁} m_mid + r_lo`, permits an arbitrary unbounded Boolean oracle on
BOTH outer limbs `(q_hi, r_lo)`, and evaluates a 5-variable rational function on
`(x, y, q_hi, m_mid, r_lo)`! -/
structure TriLimbHybridCircuit (p k₁ k₂ : ℕ) where
  oracleCuts : ℕ
  cuts : Fin oracleCuts → ℕ → ℕ → Bool
  num : (Fin oracleCuts → Bool) → MvPolynomial (Fin 5) (ZMod p)
  den : (Fin oracleCuts → Bool) → MvPolynomial (Fin 5) (ZMod p)

namespace TriLimbHybridCircuit

def signature {p k₁ k₂ : ℕ} (H : TriLimbHybridCircuit p k₁ k₂) (x : ZMod p) :
    Fin H.oracleCuts → Bool :=
  fun i => H.cuts i (triLimbHiNat k₂ x) (triLimbLoNat k₁ x)

noncomputable def maxDeg {p k₁ k₂ : ℕ} (H : TriLimbHybridCircuit p k₁ k₂) : ℕ :=
  Finset.univ.sup fun s : Fin H.oracleCuts → Bool =>
    max (H.num s).totalDegree (H.den s).totalDegree

theorem branch_maxDeg_le {p k₁ k₂ : ℕ} (H : TriLimbHybridCircuit p k₁ k₂)
    (s : Fin H.oracleCuts → Bool) :
    max (H.num s).totalDegree (H.den s).totalDegree ≤ H.maxDeg :=
  Finset.le_sup
    (f := fun b : Fin H.oracleCuts → Bool => max (H.num b).totalDegree (H.den b).totalDegree)
    (Finset.mem_univ s)

noncomputable def evalOpt {p k₁ k₂ : ℕ} [Fact p.Prime] (H : TriLimbHybridCircuit p k₁ k₂)
    (x y : ZMod p) : Option (ZMod p) :=
  let s := H.signature x
  let q := (triLimbHiNat k₂ x : ZMod p)
  let m := (triLimbMidNat k₁ k₂ x : ZMod p)
  let r := (triLimbLoNat k₁ x : ZMod p)
  let d := MvPolynomial.eval ![x, y, q, m, r] (H.den s)
  if d = 0 then none else some (MvPolynomial.eval ![x, y, q, m, r] (H.num s) / d)

theorem evalOpt_eq_some_iff {p k₁ k₂ : ℕ} [Fact p.Prime] (H : TriLimbHybridCircuit p k₁ k₂)
    (x y val : ZMod p) :
    H.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y, (triLimbHiNat k₂ x : ZMod p),
        (triLimbMidNat k₁ k₂ x : ZMod p), (triLimbLoNat k₁ x : ZMod p)] (H.den (H.signature x)) ≠ 0 ∧
      MvPolynomial.eval ![x, y, (triLimbHiNat k₂ x : ZMod p),
        (triLimbMidNat k₁ k₂ x : ZMod p), (triLimbLoNat k₁ x : ZMod p)] (H.num (H.signature x)) /
      MvPolynomial.eval ![x, y, (triLimbHiNat k₂ x : ZMod p),
        (triLimbMidNat k₁ k₂ x : ZMod p), (triLimbLoNat k₁ x : ZMod p)] (H.den (H.signature x)) =
        val := by
  unfold evalOpt; dsimp only; split_ifs with hd <;> simp [hd]

end TriLimbHybridCircuit

/-- **Master Three-Limb Outer-Split Bound on Any Prime-Order `j = 0` Curve (`p ≤ 2^w`,
`k₁ ≤ k₂ ≤ w`):**
Fixing `(q_hi, r_lo)` partitions the curve into `≤ 2^(k₁ + (w - k₂))` cells on which the entire
middle limb `m_mid` is linear with ZERO degree inflation! -/
theorem j0_triLimb_bound_sharp {p n w k₁ k₂ : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hpw : p ≤ 2 ^ w) (hk₁₂ : k₁ ≤ k₂) (hk₂w : k₂ ≤ w)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : TriLimbHybridCircuit p k₁ k₂)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 ^ (2 * (k₁ + (w - k₂)) + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ (k₁ + (w - k₂)) ∧
    (n < p → n - 1 ≤ 2 ^ (2 * (k₁ + (w - k₂)) + 1) * (6 * H.maxDeg + 2) +
      2 ^ (k₁ + (w - k₂))) := by
  have h2k1 : ((2 ^ k₁ : ℕ) : ZMod p) ≠ 0 := zmod_two_pow_ne_zero (by omega) k₁
  let sig : ℕ → Fin (2 ^ (w - k₂)) × Fin (2 ^ k₁) := fun m =>
    (⟨triLimbHiNat k₂ (j0PtX G m), limbQuotNat_lt_two_pow hpw hk₂w (j0PtX G m)⟩,
      ⟨triLimbLoNat k₁ (j0PtX G m), Nat.mod_lt _ (by positivity)⟩)
  have hR : ((Finset.Icc 1 (n - 1)).image sig).card ≤ 2 ^ (k₁ + (w - k₂)) := by
    calc ((Finset.Icc 1 (n - 1)).image sig).card
        ≤ (Finset.univ : Finset (Fin (2 ^ (w - k₂)) × Fin (2 ^ k₁))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (w - k₂) * 2 ^ k₁ := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ = 2 ^ (k₁ + (w - k₂)) := by rw [mul_comm, ← pow_add]
  let cutOf : Fin (2 ^ (w - k₂)) × Fin (2 ^ k₁) → (Fin H.oracleCuts → Bool) :=
    fun key i => H.cuts i key.1.val key.2.val
  let num : Fin (2 ^ (w - k₂)) × Fin (2 ^ k₁) → MvPolynomial (Fin 2) (ZMod p) :=
    fun key => triLimbLinearize p k₁ k₂ key.1.val key.2.val (H.num (cutOf key))
  let den : Fin (2 ^ (w - k₂)) × Fin (2 ^ k₁) → MvPolynomial (Fin 2) (ZMod p) :=
    fun key => triLimbLinearize p k₁ k₂ key.1.val key.2.val (H.den (cutOf key))
  have hdeg : ∀ key ∈ (Finset.Icc 1 (n - 1)).image sig,
      max (num key).totalDegree (den key).totalDegree ≤ H.maxDeg := by
    intro key _
    exact max_le
      (le_trans (triLimbLinearize_totalDegree_le p k₁ k₂ key.1.val key.2.val _)
        (le_trans (le_max_left _ _) (H.branch_maxDeg_le (cutOf key))))
      (le_trans (triLimbLinearize_totalDegree_le p k₁ k₂ key.1.val key.2.val _)
        (le_trans (le_max_right _ _) (H.branch_maxDeg_le (cutOf key))))
  have hmatch : ∀ m : ℕ, 1 ≤ m → m < n → J0RatMatchesAt G (num (sig m)) (den (sig m)) m := by
    intro m hm1 hmn
    have hsig_eq : cutOf (sig m) = H.signature (j0PtX G m) := by
      funext i; rfl
    have hev := (H.evalOpt_eq_some_iff _ _ _).mp (hH m hm1 hmn)
    unfold J0RatMatchesAt
    dsimp only [num, den]
    rw [eval_triLimbLinearize hk₁₂ h2k1 rfl rfl, eval_triLimbLinearize hk₁₂ h2k1 rfl rfl, hsig_eq]
    exact hev
  have hreg := j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig (2 ^ (k₁ + (w - k₂))) H.maxDeg hR num den hdeg hmatch
  have hR2 : 2 * (2 ^ (k₁ + (w - k₂))) ^ 2 = 2 ^ (2 * (k₁ + (w - k₂)) + 1) := by
    rw [← pow_mul, mul_comm (k₁ + (w - k₂)) 2, pow_succ']
  rwa [hR2] at hreg

/-- **Bitcoin `secp256k1` Three-Limb Outer-Split Floor (`k₁ + (256 - k₂) ≤ 125`):**
**`2 ^ (252 - 2 * (k₁ + (256 - k₂))) < H.maxDeg`** and **`5 ≤ H.maxDeg`**! -/
theorem secp256k1_triLimb_deg_floor {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ 256)
    (houter : k₁ + (256 - k₂) ≤ 125)
    (H : TriLimbHybridCircuit Secp256k1.p k₁ k₂)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ (252 - 2 * (k₁ + (256 - k₂))) < H.maxDeg ∧ 5 ≤ H.maxDeg := by
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_triLimb_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (w := 256)
    (b := 7) (G := Secp256k1.G) (by decide) (by decide) hk₁₂ hk₂ secp256k1_b7_ne_zero
    Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide)
    H hH').2 (by decide)
  exact secp256k1_pow_deg_floor_of_exp_bound houter hb

/-- Standard 64-bit CPU word extraction `word_j(x) = (x.val / 2^(64*j)) % 2^64` for 4×64-bit
(256-bit) or 6×64-bit (384-bit) limb arithmetic. -/
def cpuWord64 {p : ℕ} (x : ZMod p) (j : ℕ) : ℕ :=
  (x.val / 2 ^ (64 * j)) % 2 ^ 64

/-- **4×64-Bit CPU Word Decomposition Identity on `secp256k1` (`x = ∑_{j<4} 2^{64 j} w_j`):** -/
theorem secp256k1_cpu4x64_decomp (x : ZMod Secp256k1.p) :
    ((cpuWord64 x 0 + 2 ^ 64 * cpuWord64 x 1 + 2 ^ 128 * cpuWord64 x 2 +
      2 ^ 192 * cpuWord64 x 3 : ℕ) : ZMod Secp256k1.p) = x := by
  have hxlt : x.val < 2 ^ 256 := lt_trans x.val_lt Secp256k1.p_bit_bounds.2
  have hnat : cpuWord64 x 0 + 2 ^ 64 * cpuWord64 x 1 + 2 ^ 128 * cpuWord64 x 2 +
      2 ^ 192 * cpuWord64 x 3 = x.val := by
    unfold cpuWord64
    have h0 := Nat.div_add_mod x.val (2 ^ 64)
    have h1 := Nat.div_add_mod (x.val / 2 ^ 64) (2 ^ 64)
    have h2 := Nat.div_add_mod (x.val / 2 ^ 128) (2 ^ 64)
    have hd1 : x.val / 2 ^ 64 / 2 ^ 64 = x.val / 2 ^ 128 := by
      rw [Nat.div_div_eq_div_mul]; congr 1
    have hd2 : x.val / 2 ^ 128 / 2 ^ 64 = x.val / 2 ^ 192 := by
      rw [Nat.div_div_eq_div_mul]; congr 1
    have h3lt : x.val / 2 ^ 192 < 2 ^ 64 := by
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ 256 = 2 ^ 192 * 2 ^ 64 := by norm_num
      omega
    have hm3 : (x.val / 2 ^ 192) % 2 ^ 64 = x.val / 2 ^ 192 := Nat.mod_eq_of_lt h3lt
    simp only [mul_zero, pow_zero, Nat.div_one, mul_one,
      show 64 * 2 = 128 by decide, show 64 * 3 = 192 by decide, hm3]
    rw [hd2] at h2
    rw [hd1] at h1
    have hp128 : (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
    have hp192 : (2 : ℕ) ^ 192 = 2 ^ 128 * 2 ^ 64 := by norm_num
    calc x.val % 2 ^ 64 + 2 ^ 64 * (x.val / 2 ^ 64 % 2 ^ 64) +
          2 ^ 128 * (x.val / 2 ^ 128 % 2 ^ 64) + 2 ^ 192 * (x.val / 2 ^ 192)
        = x.val % 2 ^ 64 + 2 ^ 64 * (x.val / 2 ^ 64 % 2 ^ 64) +
          2 ^ 128 * (2 ^ 64 * (x.val / 2 ^ 192) + x.val / 2 ^ 128 % 2 ^ 64) := by rw [hp192]; ring
      _ = x.val % 2 ^ 64 + 2 ^ 64 * (x.val / 2 ^ 64 % 2 ^ 64) +
          2 ^ 128 * (x.val / 2 ^ 128) := by rw [h2]
      _ = x.val % 2 ^ 64 + 2 ^ 64 * (2 ^ 64 * (x.val / 2 ^ 128) + x.val / 2 ^ 64 % 2 ^ 64) := by
          rw [hp128]; ring
      _ = x.val % 2 ^ 64 + 2 ^ 64 * (x.val / 2 ^ 64) := by rw [h1]
      _ = 2 ^ 64 * (x.val / 2 ^ 64) + x.val % 2 ^ 64 := Nat.add_comm _ _
      _ = x.val := h0
  rw [hnat, ZMod.natCast_zmod_val]

/-- **4×64-Bit CPU Limb Milestones on Bitcoin's `secp256k1` (`secp256k1_cpu64_limb_milestones`):**
1. Low 64-bit CPU word `w₀` (`k = 64`): **`2 ^ 124 < D`**, **`125 ≤ depth`**;
2. High 64-bit CPU word `w₃` (`k = 192`): **`2 ^ 124 < D`**, **`125 ≤ depth`**;
3. Outer 32-bit + 32-bit halves (`k₁ = 32, k₂ = 224`): **`2 ^ 124 < D`**;
4. Outer 60-bit + 60-bit window (`k₁ = 60, k₂ = 196`): **`2 ^ 12 < D`**;
5. Full 4×64-bit CPU word router (`(w₀..w₃(x), w₀..w₃(y)) → Fin B`) with `B ≤ 2^125`:
   **`2 ^ 252 < B ^ 2 * D`**! -/
theorem secp256k1_cpu64_limb_milestones :
    (∀ H : DualLimbHybridCircuit Secp256k1.p 64, H.side = .lowRem → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 124 < H.maxDeg) ∧
    (∀ E : DualLimbExprCircuit Secp256k1.p 64, E.side = .lowRem → E.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      125 ≤ E.maxDepth) ∧
    (∀ H : DualLimbHybridCircuit Secp256k1.p 192, H.side = .highQuot → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 124 < H.maxDeg) ∧
    (∀ E : DualLimbExprCircuit Secp256k1.p 192, E.side = .highQuot → E.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      125 ≤ E.maxDepth) ∧
    (∀ H : TriLimbHybridCircuit Secp256k1.p 32 224,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 124 < H.maxDeg) ∧
    (∀ H : TriLimbHybridCircuit Secp256k1.p 60 196,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 12 < H.maxDeg) ∧
    (∀ {B : ℕ}, B ≤ 2 ^ 125 →
      ∀ (wordRouter : (Fin 4 → ℕ) × (Fin 4 → ℕ) → Fin B) (branch : Fin B → RatExpr Secp256k1.p),
        let C : FullBitRoutedRatCircuit Secp256k1.p B := {
          route := fun xy => wordRouter (fun j => cpuWord64 xy.1 j.val, fun j => cpuWord64 xy.2 j.val)
          branch := branch
        }
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 252 < B ^ 2 * C.maxDeg) := by
  refine ⟨fun H hs hy hH => ?_, fun E hs hy hE => ?_, fun H hs hy hH => ?_,
    fun E hs hy hE => ?_, fun H hH => ?_, fun H hH => ?_, fun hB wordRouter branch hC => ?_⟩
  · simpa [hy] using (secp256k1_dualLimb_low_deg_floor H hs (by omega) hH).2.1
  · simpa [hy] using (secp256k1_dualLimb_low_depth_floor E hs (by omega) hE).1
  · simpa [hy] using (secp256k1_dualLimb_high_deg_floor (by decide) H hs (by omega) hH).2.1
  · simpa [hy] using (secp256k1_dualLimb_high_depth_floor (by decide) E hs (by omega) hE).1
  · exact (secp256k1_triLimb_deg_floor (by decide) (by decide) (by decide) H hH).1
  · exact (secp256k1_triLimb_deg_floor (by decide) (by decide) (by decide) H hH).1
  · exact (secp256k1_fullBitRouted_deg_floor hB _ hC).2.1

/-- **6×64-Bit Outer CPU-Word Floor Across ALL FIVE 384-Bit `secp384k1` Candidates:**
Simultaneously extracting BOTH the bottom 64-bit CPU word `w₀` AND the top 64-bit CPU word `w₅`
(`k₁ = 64, k₂ = 320`, total outer width `64 + 64 = 128 ≤ 189`!) STILL forces **`2 ^ 124 < D`**! -/
theorem secp384k1_cpu64_outer_words_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    (H : TriLimbHybridCircuit c.p 64 320)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    2 ^ 124 < H.maxDeg := by
  have hp384 : c.p ≤ 2 ^ 384 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_triLimb_bound_sharp (p := c.p) (n := c.n) (w := 384)
    (b := (c.b : ZMod c.p)) (G := G) hparams.1 hp384 (by decide) (by decide) hb_ne hn
    hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2 H hH).1
  exact (secp384k1_pow_deg_floor_of_exp_bound c hc (s := 128) (by decide) hb).1

/-! ### 2B. Shared-Wire Cross-Strip Circuits Past `B = 2^{128}` (`SharedWireStripCircuit p B S`) -/

/-- Rational wire-combining expression over a shared bank of `L` base rational wires. -/
inductive WireCombineExpr (p L : ℕ) : Type where
  | const (c : ZMod p) : WireCombineExpr p L
  | wire (idx : Fin L) : WireCombineExpr p L
  | add (l r : WireCombineExpr p L) : WireCombineExpr p L
  | sub (l r : WireCombineExpr p L) : WireCombineExpr p L
  | mul (l r : WireCombineExpr p L) : WireCombineExpr p L
  | div (l r : WireCombineExpr p L) : WireCombineExpr p L

namespace WireCombineExpr

/-- Fan-in-2 arithmetic depth of a wire-combining expression. -/
def depth {p L : ℕ} : WireCombineExpr p L → ℕ
  | .const _ => 0
  | .wire _ => 0
  | .add l r => max l.depth r.depth + 1
  | .sub l r => max l.depth r.depth + 1
  | .mul l r => max l.depth r.depth + 1
  | .div l r => max l.depth r.depth + 1

/-- Substitute a bank of `L` shared `RatExpr p` wires into a `WireCombineExpr p L`. -/
def subst {p L : ℕ} (wires : Fin L → RatExpr p) : WireCombineExpr p L → RatExpr p
  | .const c => .const c
  | .wire idx => wires idx
  | .add l r => .add (l.subst wires) (r.subst wires)
  | .sub l r => .sub (l.subst wires) (r.subst wires)
  | .mul l r => .mul (l.subst wires) (r.subst wires)
  | .div l r => .div (l.subst wires) (r.subst wires)

/-- Depth bound: substituting wires of max depth `d_bank` into a combiner of depth `d_comb`
yields a `RatExpr p` of depth `≤ d_comb + d_bank`. -/
theorem subst_depth_le {p L : ℕ} (wires : Fin L → RatExpr p) (e : WireCombineExpr p L) :
    (e.subst wires).depth ≤ e.depth + Finset.univ.sup (fun j : Fin L => (wires j).depth) := by
  induction e with
  | const _ => simp [subst, depth, RatExpr.depth]
  | wire idx =>
    simp only [subst, depth, zero_add]
    exact Finset.le_sup (f := fun j : Fin L => (wires j).depth) (Finset.mem_univ idx)
  | add l r ihl ihr | sub l r ihl ihr | mul l r ihl ihr | div l r ihl ihr =>
    simp only [subst, depth, RatExpr.depth]
    omega

end WireCombineExpr

/-- **Shared-Wire Cross-Strip Circuit (`SharedWireStripCircuit p B S`):**
Partitions `(x, y)` into **ARBITRARILY MANY `B` strips** (even `B = 2^{256}` or `B = 2^{512}`,
reading ALL 512 bits way past `k = 128`!), while all `B` strips compute their rational output by
routing through a shared algebraic wire bank `wires : Fin wireCount → RatExpr p` using `S` binary
selector control bits `selector : Fin B → (Fin S → Bool)` and combiner recipes
`combine : (Fin S → Bool) → WireCombineExpr p wireCount`! -/
structure SharedWireStripCircuit (p B S : ℕ) where
  strip : ZMod p × ZMod p → Fin B
  wireCount : ℕ
  wires : Fin wireCount → RatExpr p
  selector : Fin B → (Fin S → Bool)
  combine : (Fin S → Bool) → WireCombineExpr p wireCount

namespace SharedWireStripCircuit

/-- Effective compiled `RatExpr p` selected by control word `u : Fin S → Bool`. -/
def effectiveBranch {p B S : ℕ} (H : SharedWireStripCircuit p B S) (u : Fin S → Bool) : RatExpr p :=
  (H.combine u).subst H.wires

/-- Exact evaluation of `SharedWireStripCircuit p B S` on `(x, y)`. -/
def evalOpt {p B S : ℕ} [Fact p.Prime] (H : SharedWireStripCircuit p B S) (x y : ZMod p) :
    Option (ZMod p) :=
  (H.effectiveBranch (H.selector (H.strip (x, y)))).evalOpt x y

/-- Maximum effective total degree across all selector control words. -/
noncomputable def effectiveMaxDeg {p B S : ℕ} (H : SharedWireStripCircuit p B S) : ℕ :=
  Finset.univ.sup fun u : Fin S → Bool =>
    max (H.effectiveBranch u).toRat.1.totalDegree (H.effectiveBranch u).toRat.2.totalDegree

/-- Maximum arithmetic depth across the shared wire bank `wires`. -/
def bankDepth {p B S : ℕ} (H : SharedWireStripCircuit p B S) : ℕ :=
  Finset.univ.sup fun j : Fin H.wireCount => (H.wires j).depth

/-- Maximum combiner depth across selector recipes `combine`. -/
noncomputable def combDepth {p B S : ℕ} (H : SharedWireStripCircuit p B S) : ℕ :=
  Finset.univ.sup fun u : Fin S → Bool => (H.combine u).depth

/-- Maximum effective arithmetic depth across all selector recipes. -/
noncomputable def effectiveMaxDepth {p B S : ℕ} (H : SharedWireStripCircuit p B S) : ℕ :=
  Finset.univ.sup fun u : Fin S → Bool => (H.effectiveBranch u).depth

theorem branch_maxDeg_le {p B S : ℕ} (H : SharedWireStripCircuit p B S) (u : Fin S → Bool) :
    max (H.effectiveBranch u).toRat.1.totalDegree (H.effectiveBranch u).toRat.2.totalDegree ≤
      H.effectiveMaxDeg :=
  Finset.le_sup
    (f := fun v : Fin S → Bool =>
      max (H.effectiveBranch v).toRat.1.totalDegree (H.effectiveBranch v).toRat.2.totalDegree)
    (Finset.mem_univ u)

theorem effectiveMaxDepth_le {p B S : ℕ} (H : SharedWireStripCircuit p B S) :
    H.effectiveMaxDepth ≤ H.combDepth + H.bankDepth := by
  unfold effectiveMaxDepth combDepth bankDepth effectiveBranch
  rw [Finset.sup_le_iff]
  intro u _
  exact le_trans ((H.combine u).subst_depth_le H.wires)
    (Nat.add_le_add_right
      (Finset.le_sup (f := fun v : Fin S → Bool => (H.combine v).depth) (Finset.mem_univ u)) _)

theorem effectiveMaxDeg_le_two_pow_depth {p B S : ℕ} (H : SharedWireStripCircuit p B S) :
    H.effectiveMaxDeg ≤ 2 ^ (H.combDepth + H.bankDepth) := by
  have h1 : H.effectiveMaxDeg ≤ 2 ^ H.effectiveMaxDepth := by
    unfold effectiveMaxDeg effectiveMaxDepth
    rw [Finset.sup_le_iff]
    intro u _
    exact le_trans (H.effectiveBranch u).maxDegree_le_two_pow_depth
      (Nat.pow_le_pow_right (by decide)
        (Finset.le_sup (f := fun v : Fin S → Bool => (H.effectiveBranch v).depth)
          (Finset.mem_univ u)))
  exact le_trans h1 (Nat.pow_le_pow_right (by decide) H.effectiveMaxDepth_le)

end SharedWireStripCircuit

/-- **Master Shared-Wire Cross-Strip Bound on Any Prime-Order `j = 0` Curve (Independent of `B`!):**
Even for arbitrarily huge strip count `B` (`B = 2^{256}`, `B = 2^{512}`, ANY `B : ℕ`!) and ANY
wire bank size `wireCount`, if at most `C` distinct effective selector states / wire-combination
recipes are realized across `{1, ..., n - 1}`, then the circuit satisfies the exact sharp
Riemann–Roch bound with `R = C`! -/
theorem j0_sharedWireStrip_bound_sharp {p n B S C : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : SharedWireStripCircuit p B S)
    (hC : ((Finset.Icc 1 (n - 1)).image fun m =>
      H.selector (H.strip (j0PtX G m, j0PtY G m))).card ≤ C)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 * C ^ 2 * (6 * H.effectiveMaxDeg + 2) + 3 * C ∧
    (n < p → n - 1 ≤ 2 * C ^ 2 * (6 * H.effectiveMaxDeg + 2) + C) := by
  let sig : ℕ → (Fin S → Bool) := fun m => H.selector (H.strip (j0PtX G m, j0PtY G m))
  let num : (Fin S → Bool) → MvPolynomial (Fin 2) (ZMod p) := fun u => (H.effectiveBranch u).toRat.1
  let den : (Fin S → Bool) → MvPolynomial (Fin 2) (ZMod p) := fun u => (H.effectiveBranch u).toRat.2
  exact j0_full_region_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    sig C H.effectiveMaxDeg hC num den (fun u _ => H.branch_maxDeg_le u)
    (fun m hm1 hmn => RatExpr.evalOpt_eq_div _ _ _ _ (hH m hm1 hmn))

/-- **Bitcoin `secp256k1` Shared-Wire Cross-Strip Floor (Independent of `B` — Holds Even for
`B = 2 ^ 256` and `B = 2 ^ 512`!):**
Whenever at most `C ≤ 2 ^ 125` distinct effective wire-combination recipes occur across all `B`
strips (automatic whenever `S ≤ 125` selector control bits!),
**`2 ^ 252 < C ^ 2 * H.effectiveMaxDeg`** AND **`2 ^ 252 < C ^ 2 * 2 ^ (H.combDepth + H.bankDepth)`**! -/
theorem secp256k1_sharedWireStrip_deg_floor {B S C : ℕ} (hC_le : C ≤ 2 ^ 125)
    (H : SharedWireStripCircuit Secp256k1.p B S)
    (hC : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      H.selector (H.strip (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))).card ≤ C)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ 252 < C ^ 2 * H.effectiveMaxDeg ∧
    2 ^ 252 < C ^ 2 * 2 ^ (H.combDepth + H.bankDepth) := by
  have hC' : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      H.selector (H.strip (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m))).card ≤ C := by
    have heq : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
        H.selector (H.strip (j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m))) =
        ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
          H.selector (H.strip (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))) := by
      refine Finset.image_congr fun m hm => ?_
      have hi := Finset.mem_Icc.mp hm
      rcases secp256k1_j0Pt_eq_pt hi.1 (by omega) with ⟨hx, hy⟩
      rw [hx, hy]
    rw [heq]; exact hC
  have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]; exact hH m hm1 hmn
  have hb := (j0_sharedWireStrip_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) H hC' hH').2 (by decide)
  have hprod := secp256k1_deg_floor_of_full_region_bound hC_le hb
  exact ⟨hprod, lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ H.effectiveMaxDeg_le_two_pow_depth)⟩

/-- Direct selector-bit specialization (`S ≤ 125`, ANY `B : ℕ` — even `B = 2 ^ 256` or
`B = 2 ^ 512`!): **`2 ^ (252 - 2 * S) < H.effectiveMaxDeg`** and
**`253 - 2 * S ≤ H.combDepth + H.bankDepth`**! -/
theorem secp256k1_sharedWireStrip_selector_floor {B S : ℕ} (hS : S ≤ 125)
    (H : SharedWireStripCircuit Secp256k1.p B S)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ (252 - 2 * S) < H.effectiveMaxDeg ∧
    253 - 2 * S ≤ H.combDepth + H.bankDepth := by
  have hC : ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
      H.selector (H.strip (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))).card ≤ 2 ^ S := by
    calc _ ≤ (Finset.univ : Finset (Fin S → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ S := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hfl := secp256k1_sharedWireStrip_deg_floor (Nat.pow_le_pow_right (by decide) hS) H hC hH
  have hdeg : 2 ^ (252 - 2 * S) < H.effectiveMaxDeg := by
    by_contra hle; push Not at hle
    have hmul : (2 ^ S) ^ 2 * H.effectiveMaxDeg ≤ 2 ^ 252 := by
      calc (2 ^ S) ^ 2 * H.effectiveMaxDeg
          ≤ (2 ^ S) ^ 2 * 2 ^ (252 - 2 * S) := Nat.mul_le_mul_left _ hle
        _ = 2 ^ (2 * S) * 2 ^ (252 - 2 * S) := by rw [← pow_mul, mul_comm S 2]
        _ = 2 ^ (2 * S + (252 - 2 * S)) := (pow_add 2 _ _).symm
        _ = 2 ^ 252 := by congr 1; omega
    omega
  have hdep : 253 - 2 * S ≤ H.combDepth + H.bankDepth := by
    by_contra hlt; push Not at hlt
    have hpow : 2 ^ (H.combDepth + H.bankDepth) ≤ 2 ^ (252 - 2 * S) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hle := H.effectiveMaxDeg_le_two_pow_depth
    omega
  exact ⟨hdeg, hdep⟩

/-- **Concrete `B = 2 ^ 256` and `B = 2 ^ 512` Shared-Wire Cross-Strip Milestones on `secp256k1`:**
* `B = 2 ^ 256` strips, `S = 60` selector bits → **`2 ^ 132 < D`**, **`133 ≤ combDepth + bankDepth`**;
* `B = 2 ^ 512` strips, `S = 0` selector bits → **`2 ^ 252 < D`**, **`253 ≤ combDepth + bankDepth`**;
* `B = 2 ^ 512` strips, `S = 125` selector bits → **`5 ≤ D`**, **`3 ≤ combDepth + bankDepth`**! -/
theorem secp256k1_sharedWireStrip_milestones :
    (∀ H : SharedWireStripCircuit Secp256k1.p (2 ^ 256) 60,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 132 < H.effectiveMaxDeg ∧ 133 ≤ H.combDepth + H.bankDepth) ∧
    (∀ H : SharedWireStripCircuit Secp256k1.p (2 ^ 512) 0,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < H.effectiveMaxDeg ∧ 253 ≤ H.combDepth + H.bankDepth) ∧
    (∀ H : SharedWireStripCircuit Secp256k1.p (2 ^ 512) 125,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.effectiveMaxDeg ∧ 3 ≤ H.combDepth + H.bankDepth) := by
  refine ⟨fun H hH => secp256k1_sharedWireStrip_selector_floor (by decide) H hH,
    fun H hH => secp256k1_sharedWireStrip_selector_floor (by decide) H hH,
    fun H hH => ?_⟩
  have hfl := secp256k1_sharedWireStrip_selector_floor (by decide) H hH
  exact ⟨by omega, hfl.2⟩

/-- **All Five 384-Bit `secp384k1` Shared-Wire Cross-Strip Floor (Independent of `B`, e.g.,
`B = 2 ^ 768`!):** -/
theorem secp384k1_sharedWireStrip_deg_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {B S C : ℕ} (hC_le : C ≤ 2 ^ 189)
    (H : SharedWireStripCircuit c.p B S)
    (hC : ((Finset.Icc 1 (c.n - 1)).image fun m =>
      H.selector (H.strip (j0PtX (b := (c.b : ZMod c.p)) G m,
        j0PtY (b := (c.b : ZMod c.p)) G m))).card ≤ C)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    2 ^ 380 < C ^ 2 * H.effectiveMaxDeg ∧
    2 ^ 380 < C ^ 2 * 2 ^ (H.combDepth + H.bankDepth) := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hb := (j0_sharedWireStrip_bound_sharp (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
    (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2
    H hC hH).1
  have hprod := secp384k1_deg_floor_of_full_region_bound c hc hC_le hb
  exact ⟨hprod, lt_of_lt_of_le hprod (Nat.mul_le_mul_left _ H.effectiveMaxDeg_le_two_pow_depth)⟩

end Pillar2MultiLimbAndSharedWire

/-! ## Section 3 (Pillar 3): Carry-Bounded / Shift-Coherent Cross-Strip Circuits (`cross_strip_coherence_deg_floor`) -/

section Pillar3CrossStripCoherence

/-! ### 3A. Exact Bivariate Elliptic-Curve Shift Polynomials (`totalDegree ≤ 3 D`) & Cross-Strip Obstruction (`≤ 4 D`) -/

/-- Linear denominator factor `L(X, Y) = X - xR` (`totalDegree ≤ 1`). -/
noncomputable def shiftL {p : ℕ} (xR : ZMod p) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 0 - MvPolynomial.C xR

/-- Degree-`2` bivariate numerator `N_x(X, Y) = xR X² + xR² X - 2 yR Y + 2 b` satisfying
`N_x(x, y) = (x - xR)² · x(P + R)` identically on `y² = x³ + b`! -/
noncomputable def shiftNx {p : ℕ} (b xR yR : ZMod p) : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.C xR * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (xR ^ 2) * MvPolynomial.X 0 -
    MvPolynomial.C (2 * yR) * MvPolynomial.X 1 +
    MvPolynomial.C (2 * b)

/-- Degree-`3` bivariate numerator `N_y(X, Y)` satisfying `N_y(x, y) = (x - xR)³ · y(P + R)`
identically on `y² = x³ + b`! -/
noncomputable def shiftNy {p : ℕ} (b xR yR : ZMod p) : MvPolynomial (Fin 2) (ZMod p) :=
  (MvPolynomial.X 1 - MvPolynomial.C yR) *
      (MvPolynomial.C (-(3 * xR ^ 2)) * MvPolynomial.X 0 +
        MvPolynomial.C (2 * yR) * MvPolynomial.X 1 +
        MvPolynomial.C (xR ^ 3 - 2 * b)) -
    MvPolynomial.C yR * (MvPolynomial.X 0 - MvPolynomial.C xR) ^ 3

private theorem shiftL_totalDegree_le {p : ℕ} (xR : ZMod p) :
    (shiftL xR).totalDegree ≤ 1 := by
  unfold shiftL
  exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (mvpoly2_totalDegree_X_le 0) (by simp))

private theorem shiftNx_totalDegree_le {p : ℕ} (b xR yR : ZMod p) :
    (shiftNx b xR yR).totalDegree ≤ 2 := by
  unfold shiftNx
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
    mvpoly2_totalDegree_X_le 0
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
    mvpoly2_totalDegree_X_le 1
  have hsq : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 2 := by
    calc (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod p)).totalDegree
        ≤ 2 * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).totalDegree :=
          mvpoly2_totalDegree_pow_le _ 2
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hx0
      _ = 2 := by decide
  have ht1 : (MvPolynomial.C xR * MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  have ht2 : (MvPolynomial.C (xR ^ 2) * MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  have ht3 : (MvPolynomial.C (2 * yR) * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  refine le_trans (MvPolynomial.totalDegree_add _ _)
    (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 2))
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ht3)
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le ht1 ht2)

private theorem shiftNy_totalDegree_le {p : ℕ} (b xR yR : ZMod p) :
    (shiftNy b xR yR).totalDegree ≤ 3 := by
  unfold shiftNy
  have hx0 := mvpoly2_totalDegree_X_le (p := p) 0
  have hx1 := mvpoly2_totalDegree_X_le (p := p) 1
  have h1 : (MvPolynomial.X 1 - MvPolynomial.C yR : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_sub _ _)
      (max_le hx1 (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
  have h2a : (MvPolynomial.C (-(3 * xR ^ 2)) * MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  have h2b : (MvPolynomial.C (2 * yR) * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  have h2 : (MvPolynomial.C (-(3 * xR ^ 2)) * MvPolynomial.X 0 +
      MvPolynomial.C (2 * yR) * MvPolynomial.X 1 +
      MvPolynomial.C (xR ^ 3 - 2 * b) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h2a h2b)
  have hprod : ((MvPolynomial.X 1 - MvPolynomial.C yR) *
      (MvPolynomial.C (-(3 * xR ^ 2)) * MvPolynomial.X 0 +
        MvPolynomial.C (2 * yR) * MvPolynomial.X 1 +
        MvPolynomial.C (xR ^ 3 - 2 * b)) : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 3 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  have hcub : ((MvPolynomial.X 0 - MvPolynomial.C xR) ^ 3 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 3 := by
    have hL := shiftL_totalDegree_le xR
    unfold shiftL at hL
    calc ((MvPolynomial.X 0 - MvPolynomial.C xR) ^ 3 : MvPolynomial (Fin 2) (ZMod p)).totalDegree
        ≤ 3 * (MvPolynomial.X 0 - MvPolynomial.C xR : MvPolynomial (Fin 2) (ZMod p)).totalDegree :=
          mvpoly2_totalDegree_pow_le _ 3
      _ ≤ 3 * 1 := Nat.mul_le_mul_left 3 hL
      _ = 3 := by decide
  have htail : (MvPolynomial.C yR * (MvPolynomial.X 0 - MvPolynomial.C xR) ^ 3 :
      MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 3 :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hprod htail)

/-- Exact lifted curve-shift polynomial `j0ShiftPoly b xR yR D P ∈ 𝔽_p[X, Y]`, satisfying:
1. `totalDegree ≤ 3 * D` whenever `P.totalDegree ≤ D`;
2. `eval ![x, y] (j0ShiftPoly b xR yR D P) = (x - xR)^(3 D) * eval ![x(P+R), y(P+R)] P`! -/
noncomputable def j0ShiftPoly {p : ℕ} (b xR yR : ZMod p) (D : ℕ)
    (P : MvPolynomial (Fin 2) (ZMod p)) : MvPolynomial (Fin 2) (ZMod p) :=
  ∑ m ∈ P.support,
    MvPolynomial.C (P.coeff m) *
      shiftNx b xR yR ^ (m 0) *
      shiftNy b xR yR ^ (m 1) *
      shiftL xR ^ (3 * D - 2 * m 0 - 3 * m 1)

/-- Degree bound: `(j0ShiftPoly b xR yR D P).totalDegree ≤ 3 * D` whenever `P.totalDegree ≤ D`. -/
theorem j0ShiftPoly_totalDegree_le {p : ℕ} (b xR yR : ZMod p) {D : ℕ}
    {P : MvPolynomial (Fin 2) (ZMod p)} (hP : P.totalDegree ≤ D) :
    (j0ShiftPoly b xR yR D P).totalDegree ≤ 3 * D := by
  unfold j0ShiftPoly
  apply mvpoly2_totalDegree_sum_le
  intro m hm
  have hsum : m 0 + m 1 ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    omega
  have hNx : (shiftNx b xR yR ^ m 0).totalDegree ≤ 2 * m 0 := by
    calc (shiftNx b xR yR ^ m 0).totalDegree
        ≤ m 0 * (shiftNx b xR yR).totalDegree := mvpoly2_totalDegree_pow_le _ _
      _ ≤ m 0 * 2 := Nat.mul_le_mul_left _ (shiftNx_totalDegree_le b xR yR)
      _ = 2 * m 0 := mul_comm _ _
  have hNy : (shiftNy b xR yR ^ m 1).totalDegree ≤ 3 * m 1 := by
    calc (shiftNy b xR yR ^ m 1).totalDegree
        ≤ m 1 * (shiftNy b xR yR).totalDegree := mvpoly2_totalDegree_pow_le _ _
      _ ≤ m 1 * 3 := Nat.mul_le_mul_left _ (shiftNy_totalDegree_le b xR yR)
      _ = 3 * m 1 := mul_comm _ _
  have hL : (shiftL xR ^ (3 * D - 2 * m 0 - 3 * m 1)).totalDegree ≤ 3 * D - 2 * m 0 - 3 * m 1 := by
    calc (shiftL xR ^ (3 * D - 2 * m 0 - 3 * m 1)).totalDegree
        ≤ (3 * D - 2 * m 0 - 3 * m 1) * (shiftL xR).totalDegree := mvpoly2_totalDegree_pow_le _ _
      _ ≤ (3 * D - 2 * m 0 - 3 * m 1) * 1 := Nat.mul_le_mul_left _ (shiftL_totalDegree_le xR)
      _ = 3 * D - 2 * m 0 - 3 * m 1 := mul_one _
  have h1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (P.coeff m) * shiftNx b xR yR ^ m 0 * shiftNy b xR yR ^ m 1)
    (shiftL xR ^ (3 * D - 2 * m 0 - 3 * m 1))
  have h2 := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (P.coeff m) * shiftNx b xR yR ^ m 0) (shiftNy b xR yR ^ m 1)
  have h3 := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff m)) (shiftNx b xR yR ^ m 0)
  rw [MvPolynomial.totalDegree_C] at h3
  omega

/-- Exact point-addition coordinate identity over ANY `j = 0` curve `W` over ANY field `L` with
`φ : ZMod p →+* L`, avoiding all `.map`/`.baseChange` definitional-equality friction! -/
private theorem j0_weierstrass_add_shiftPoly_coords {p : ℕ} {b : ZMod p}
    {L : Type*} [Field L] [DecidableEq L] (φ : ZMod p →+* L)
    (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = φ b)
    {x y : L} {xR yR : ZMod p}
    (h₁ : W.Nonsingular x y)
    (h₂ : W.Nonsingular (φ xR) (φ yR))
    (hxne : x ≠ φ xR) :
    ∃ h₃ : W.Nonsingular
      (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2)
      (MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3),
      WeierstrassCurve.Affine.Point.some x y h₁ +
          WeierstrassCurve.Affine.Point.some (φ xR) (φ yR) h₂ =
        WeierstrassCurve.Affine.Point.some
          (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2)
          (MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3) h₃ := by
  have hck : y ^ 2 = x ^ 3 + φ b := by
    have := (WeierstrassCurve.Affine.equation_iff (W := W) x y).mp h₁.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this; linear_combination this
  have hcr : (φ yR) ^ 2 = (φ xR) ^ 3 + φ b := by
    have := (WeierstrassCurve.Affine.equation_iff (W := W) (φ xR) (φ yR)).mp h₂.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this; linear_combination this
  have hdx : x - φ xR ≠ 0 := sub_ne_zero.mpr hxne
  have hsl : W.slope x (φ xR) y (φ yR) = (y - φ yR) / (x - φ xR) :=
    WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hNx_val : MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) =
      φ xR * x ^ 2 + (φ xR) ^ 2 * x - 2 * φ yR * y + 2 * φ b := by
    unfold shiftNx
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, map_ofNat]
  have hNy_val : MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) =
      (y - φ yR) * (φ xR * (x - φ xR) ^ 2 - MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR)) -
        φ yR * (x - φ xR) ^ 3 := by
    rw [hNx_val]
    unfold shiftNy
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul, map_pow, map_neg,
      map_ofNat]
    ring
  have hx' : W.addX x (φ xR) (W.slope x (φ xR) y (φ yR)) =
      MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 := by
    rw [hsl, WeierstrassCurve.Affine.addX, ha₁, ha₂, hNx_val]
    apply mul_right_cancel₀ (pow_ne_zero 2 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    have hsq : ((y - φ yR) / (x - φ xR)) ^ 2 * (x - φ xR) ^ 2 = (y - φ yR) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    linear_combination hsq + hck + hcr
  have hy' : W.addY x (φ xR) y (W.slope x (φ xR) y (φ yR)) =
      MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ha₁, ha₃, hx', hsl, hNy_val]
    apply mul_right_cancel₀ (pow_ne_zero 3 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdx)]
    have h1 : (y - φ yR) / (x - φ xR) * (x - φ xR) = y - φ yR := div_mul_cancel₀ _ hdx
    have h2 : MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 * (x - φ xR) ^ 2 =
        MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) := div_mul_cancel₀ _ (pow_ne_zero 2 hdx)
    have hprod : (y - φ yR) / (x - φ xR) *
        (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3 =
        (y - φ yR) * (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) - x * (x - φ xR) ^ 2) := by
      calc (y - φ yR) / (x - φ xR) *
            (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3
          = ((y - φ yR) / (x - φ xR) * (x - φ xR)) *
              ((MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 * (x - φ xR) ^ 2) -
                x * (x - φ xR) ^ 2) := by ring
        _ = (y - φ yR) * (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) - x * (x - φ xR) ^ 2) := by
            rw [h1, h2]
    linear_combination -hprod
  have hns₃ : W.Nonsingular
      (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2)
      (MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3) := by
    rw [← hx', ← hy']
    exact W.nonsingular_add h₁ h₂ (fun h => hxne h.1)
  refine ⟨hns₃, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx', hy'⟩

/-- Exact evaluation identity for `j0ShiftPoly` over ANY field extension `φ : ZMod p →+* L`. -/
theorem eval₂_j0ShiftPoly {p : ℕ} {L : Type*} [Field L] (φ : ZMod p →+* L)
    (b xR yR : ZMod p) {D : ℕ} {P : MvPolynomial (Fin 2) (ZMod p)} (hP : P.totalDegree ≤ D)
    {x y : L} (hxne : x ≠ φ xR) :
    MvPolynomial.eval₂ φ ![x, y] (j0ShiftPoly b xR yR D P) =
      (x - φ xR) ^ (3 * D) *
        MvPolynomial.eval₂ φ
          ![MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2,
            MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3] P := by
  have hdx : x - φ xR ≠ 0 := sub_ne_zero.mpr hxne
  set nx := MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR)
  set ny := MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR)
  have hL_eval : MvPolynomial.eval₂ φ ![x, y] (shiftL xR) = x - φ xR := by
    simp [shiftL]
  unfold j0ShiftPoly
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : m 0 + m 1 ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    omega
  have hprod : (∏ i : Fin 2, ![nx / (x - φ xR) ^ 2, ny / (x - φ xR) ^ 3] i ^ m i) =
      (nx / (x - φ xR) ^ 2) ^ m 0 * (ny / (x - φ xR) ^ 3) ^ m 1 := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, hL_eval]
  change φ (P.coeff m) * nx ^ m 0 * ny ^ m 1 * (x - φ xR) ^ (3 * D - 2 * m 0 - 3 * m 1) =
    (x - φ xR) ^ (3 * D) * (φ (P.coeff m) * ((nx / (x - φ xR) ^ 2) ^ m 0 *
      (ny / (x - φ xR) ^ 3) ^ m 1))
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  have hexp : 2 * m 0 + 3 * m 1 + (3 * D - 2 * m 0 - 3 * m 1) = 3 * D := by omega
  have hsplit : (x - φ xR) ^ (3 * D) =
      (x - φ xR) ^ (2 * m 0) * (x - φ xR) ^ (3 * m 1) *
        (x - φ xR) ^ (3 * D - 2 * m 0 - 3 * m 1) := by
    rw [← pow_add, ← pow_add, hexp]
  rw [hsplit]
  have hp1 : (x - φ xR) ^ (2 * m 0) ≠ 0 := pow_ne_zero _ hdx
  have hp2 : (x - φ xR) ^ (3 * m 1) ≠ 0 := pow_ne_zero _ hdx
  field_simp [hp1, hp2]

/-- **Cross-Strip Shift Obstruction Polynomial (`j0CrossShiftPoly b xR yR D P₁ Q₁ P₂ Q₂ c`):**
Clears denominators `(X - xR)^(3 D)` in `P₂(P + R) / Q₂(P + R) - P₁(P) / Q₁(P) - c`, producing a
bivariate polynomial in `𝔽_p[X, Y]` of total degree **`≤ 4 * D`**! -/
noncomputable def j0CrossShiftPoly {p : ℕ} (b xR yR : ZMod p) (D : ℕ)
    (P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) (ZMod p)) (c : ZMod p) :
    MvPolynomial (Fin 2) (ZMod p) :=
  j0ShiftPoly b xR yR D P₂ * Q₁ - j0ShiftPoly b xR yR D Q₂ * (P₁ + MvPolynomial.C c * Q₁)

theorem j0CrossShiftPoly_totalDegree_le {p : ℕ} (b xR yR : ZMod p) {D : ℕ}
    {P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) (ZMod p)}
    (hP₁ : P₁.totalDegree ≤ D) (hQ₁ : Q₁.totalDegree ≤ D)
    (hP₂ : P₂.totalDegree ≤ D) (hQ₂ : Q₂.totalDegree ≤ D) (c : ZMod p) :
    (j0CrossShiftPoly b xR yR D P₁ Q₁ P₂ Q₂ c).totalDegree ≤ 4 * D := by
  unfold j0CrossShiftPoly
  have h1 : (j0ShiftPoly b xR yR D P₂ * Q₁).totalDegree ≤ 4 * D := by
    have ha := j0ShiftPoly_totalDegree_le b xR yR hP₂
    have hm := MvPolynomial.totalDegree_mul (j0ShiftPoly b xR yR D P₂) Q₁
    omega
  have hPQ : (P₁ + MvPolynomial.C c * Q₁).totalDegree ≤ D := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le hP₁ ?_)
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C]; omega)
  have h2 : (j0ShiftPoly b xR yR D Q₂ * (P₁ + MvPolynomial.C c * Q₁)).totalDegree ≤ 4 * D := by
    have ha := j0ShiftPoly_totalDegree_le b xR yR hQ₂
    have hm := MvPolynomial.totalDegree_mul (j0ShiftPoly b xR yR D Q₂) (P₁ + MvPolynomial.C c * Q₁)
    omega
  exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le h1 h2)

private theorem j0Pt_spec_dual {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hord : addOrderOf G = n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ hns : (j0AffCurve p b).Nonsingular (j0PtX G m) (j0PtY G m),
      m • G = WeierstrassCurve.Affine.Point.some (j0PtX G m) (j0PtY G m) hns := by
  have hne : m • G ≠ 0 := by
    intro h0
    have hdvd : n ∣ m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold j0PtX j0PtY
  cases hP : m • G with
  | zero => exact absurd hP hne
  | some x y hns => exact ⟨hns, rfl⟩

private theorem j0_eq_or_sub_of_ptX_eq_dual {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hord : addOrderOf G = n)
    {k k₀ : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ < n)
    (hX : j0PtX G k = j0PtX G k₀) :
    k = k₀ ∨ k = n - k₀ := by
  obtain ⟨hns_k, hPk⟩ := j0Pt_spec_dual hord hk1 hkn
  obtain ⟨hns_0, hP0⟩ := j0Pt_spec_dual hord hk₀1 hk₀n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_0)).mp hX
  rw [← hPk, ← hP0] at hiff
  rcases hiff with heq | hneg
  · left
    rcases le_total k k₀ with hle | hle
    · have hsub : (k₀ - k) • G = 0 := by
        have hadd : (k₀ - k) • G + k • G = k₀ • G := by rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ k₀ - k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k₀ - k) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    · have hsub : (k - k₀) • G = 0 := by
        have hadd : (k - k₀) • G + k₀ • G = k • G := by rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [← heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ k - k₀ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k - k₀) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
  · right
    have hsum : (k + k₀) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
    have hdvd : n ∣ k + k₀ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsum
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left n hq2; omega
        · omega
    subst hq1; omega

/-- **Exact Per-Pair Cross-Strip Root-Counting Bound (`j0_cross_shift_pair_card_le`):**
For ANY two rational functions `(P₁, Q₁)` and `(P₂, Q₂)` of total degree `≤ D`, ANY shift
`1 ≤ s < n`, and ANY target difference `c : ZMod p` such that `P₂/Q₂ ∘ τ_s - P₁/Q₁ ≢ c`
identically on the curve (`¬ IsZeroOnCurve b (j0CrossShiftPoly b (j0PtX G s) (j0PtY G s) D P₁ Q₁ P₂ Q₂ c)`),
at most **`12 * D + 2`** points `m ∈ S` can satisfy `P₂/Q₂((m + s) G) - P₁/Q₁(m G) = c`! -/
theorem j0_cross_shift_pair_card_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {s D : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin 2) (ZMod p))
    (hP₁ : P₁.totalDegree ≤ D) (hQ₁ : Q₁.totalDegree ≤ D)
    (hP₂ : P₂.totalDegree ≤ D) (hQ₂ : Q₂.totalDegree ≤ D)
    (c : ZMod p)
    (hnondeg : ¬ IsZeroOnCurve b (j0CrossShiftPoly b (j0PtX G s) (j0PtY G s) D P₁ Q₁ P₂ Q₂ c))
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 (n - 1))
    (hA_shift : ∀ m ∈ A, m + s < n)
    (hA_rel : ∀ m ∈ A,
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁ ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] P₂ /
        MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ -
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] P₁ /
        MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁ = c) :
    A.card ≤ 12 * D + 2 := by
  classical
  set Φ := j0CrossShiftPoly b (j0PtX G s) (j0PtY G s) D P₁ Q₁ P₂ Q₂ c
  have hΦ_deg : Φ.totalDegree ≤ 4 * D := j0CrossShiftPoly_totalDegree_le _ _ _ hP₁ hQ₁ hP₂ hQ₂ c
  have hbez := j0_poly_zeros_card_le hp5 hn_prime hn3 hord Φ hnondeg
  let AClean := A.filter fun m => j0PtX G m ≠ j0PtX G s
  let ABad := A.filter fun m => j0PtX G m = j0PtX G s
  have hsplit : A.card = AClean.card + ABad.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext m; simp only [AClean, ABad, Finset.mem_union, Finset.mem_filter]
      by_cases h : j0PtX G m = j0PtX G s <;> simp [h]
    · rw [Finset.disjoint_left]; intro m h1 h2
      simp only [AClean, ABad, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
  have hclean_sub : AClean ⊆ (Finset.Icc 1 (n - 1)).filter fun m =>
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] Φ = 0 := by
    intro m hm
    simp only [AClean, Finset.mem_filter] at hm
    rcases hm with ⟨hmA, hxne⟩
    have hm_i := Finset.mem_Icc.mp (hA_sub hmA)
    have hms := hA_shift m hmA
    refine Finset.mem_filter.mpr ⟨hA_sub hmA, ?_⟩
    obtain ⟨hns_m, hPm⟩ := j0Pt_spec_dual hord hm_i.1 (by omega)
    obtain ⟨hns_s, hPs⟩ := j0Pt_spec_dual hord hs1 hsn
    obtain ⟨hns_ms, hPms⟩ := j0Pt_spec_dual hord (m := m + s) (by omega) hms
    obtain ⟨hns_add, hadd_coords⟩ := j0_weierstrass_add_shiftPoly_coords (RingHom.id (ZMod p))
      (j0AffCurve p b) rfl rfl rfl rfl rfl (xR := j0PtX G s) (yR := j0PtY G s) hns_m hns_s hxne
    have hsum_G : (m + s) • G = m • G + s • G := add_nsmul G m s
    rw [hPms, hPm, hPs] at hsum_G
    have hadd_eq := hsum_G.trans hadd_coords
    have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hadd_eq
    simp only [MvPolynomial.eval₂_id, RingHom.id_apply] at hcoords
    rcases hA_rel m hmA with ⟨hq1, hq2, hdiff⟩
    have hEvP2 := eval₂_j0ShiftPoly (RingHom.id (ZMod p)) b (j0PtX G s) (j0PtY G s) hP₂
      (y := j0PtY G m) hxne
    have hEvQ2 := eval₂_j0ShiftPoly (RingHom.id (ZMod p)) b (j0PtX G s) (j0PtY G s) hQ₂
      (y := j0PtY G m) hxne
    simp only [MvPolynomial.eval₂_id, RingHom.id_apply] at hEvP2 hEvQ2
    dsimp only [Φ, j0CrossShiftPoly]
    simp only [map_sub, map_mul, map_add, MvPolynomial.eval_C]
    rw [hEvP2, hEvQ2, ← hcoords.1, ← hcoords.2]
    have hcross :
        MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] P₂ *
          MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁ -
        MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ *
          (MvPolynomial.eval ![j0PtX G m, j0PtY G m] P₁ +
            c * MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁) = 0 := by
      have h1 : MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] P₂ /
          MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ =
          MvPolynomial.eval ![j0PtX G m, j0PtY G m] P₁ /
            MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁ + c := by
        linear_combination hdiff
      have h2 := congrArg (fun z => z * (MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ *
          MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁)) h1
      have hL : MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] P₂ /
            MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ *
            (MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ *
              MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁) =
          MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] P₂ *
            MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁ := by
        field_simp [hq2]
      have hR : (MvPolynomial.eval ![j0PtX G m, j0PtY G m] P₁ /
            MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁ + c) *
            (MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ *
              MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁) =
          MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₂ *
            (MvPolynomial.eval ![j0PtX G m, j0PtY G m] P₁ +
              c * MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₁) := by
        field_simp [hq1]
      rw [hL, hR] at h2
      exact sub_eq_zero.mpr h2
    linear_combination (j0PtX G m - j0PtX G s) ^ (3 * D) * hcross
  have hclean_le : AClean.card ≤ 12 * D := by
    calc AClean.card
        ≤ ((Finset.Icc 1 (n - 1)).filter fun m => MvPolynomial.eval ![j0PtX G m, j0PtY G m] Φ = 0).card :=
          Finset.card_le_card hclean_sub
      _ ≤ 3 * Φ.totalDegree := hbez
      _ ≤ 3 * (4 * D) := Nat.mul_le_mul_left 3 hΦ_deg
      _ = 12 * D := by ring
  have hbad_sub : ABad ⊆ {s, n - s} := by
    intro m hm
    simp only [ABad, Finset.mem_filter] at hm
    have hm_i := Finset.mem_Icc.mp (hA_sub hm.1)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact j0_eq_or_sub_of_ptX_eq_dual hord hm_i.1 (by omega) hs1 hsn hm.2
  have hbad_le : ABad.card ≤ 2 :=
    le_trans (Finset.card_le_card hbad_sub) (by
      calc ({s, n - s} : Finset ℕ).card ≤ ({n - s} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp)
  omega

/-- **Master Cross-Strip Shift-Coherence Theorem (`cross_strip_coherence_deg_floor`):**
Suppose a circuit partitions into ANY number of strips `ι` (even `B = 2^{200}` or `B = 2^{256}`!),
where each strip `r : ι` uses a rational function `(num r, den r)` of total degree `≤ D`, AND
there exists a fixed shift `1 ≤ s < n` such that on a set `S ⊆ {m ∈ [1, n - 1] | m + s < n}`
of size `M = S.card`, the strip transition `m ↦ (strip m, strip (m + s))` falls into at most `T`
distinct non-shift-equivalent difference-relation classes `(r₁, r₂)` with
`R_{r₂}((m + s) G) - R_{r₁}(m G) = s`:
1. **`S.card ≤ T * (12 * D + 2)`** (hence `S.card > T * (12 * D + 2)` is **IMPOSSIBLE**!);
2. For EVERY `1 ≤ T`: **`S.card / (12 * T) ≤ D`**! -/
theorem cross_strip_coherence_deg_floor {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {ι : Type*} [DecidableEq ι]
    (strip : ℕ → ι) (num den : ι → MvPolynomial (Fin 2) (ZMod p)) (D : ℕ)
    (hdeg : ∀ r : ι, max (num r).totalDegree (den r).totalDegree ≤ D)
    {s T : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_shift : ∀ m ∈ S, m + s < n)
    (hT : (S.image fun m => (strip m, strip (m + s))).card ≤ T)
    (hnondeg : ∀ pair ∈ S.image (fun m => (strip m, strip (m + s))),
      ¬ IsZeroOnCurve b
        (j0CrossShiftPoly b (j0PtX G s) (j0PtY G s) D
          (num pair.1) (den pair.1) (num pair.2) (den pair.2) (s : ZMod p)))
    (hrel : ∀ m ∈ S,
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den (strip m)) ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] (den (strip (m + s))) ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] (num (strip (m + s))) /
        MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] (den (strip (m + s))) -
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] (num (strip m)) /
        MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den (strip m)) = (s : ZMod p)) :
    S.card ≤ T * (12 * D + 2) ∧ (1 ≤ T → S.card / (12 * T) ≤ D) := by
  classical
  let τ : ℕ → ι × ι := fun m => (strip m, strip (m + s))
  have hpart : S.card = ∑ pair ∈ S.image τ, (S.filter fun m => τ m = pair).card := by
    have hbi : S = (S.image τ).biUnion fun pair => S.filter fun m => τ m = pair := by
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hm => ⟨τ m, ⟨m, hm, rfl⟩, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro p₁ _ p₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hpiece : ∀ pair ∈ S.image τ, (S.filter fun m => τ m = pair).card ≤ 12 * D + 2 := by
    intro pair hpair
    set A := S.filter fun m => τ m = pair
    have hA_sub : A ⊆ Finset.Icc 1 (n - 1) := Finset.Subset.trans (Finset.filter_subset _ _) hS_sub
    have hA_shift : ∀ m ∈ A, m + s < n := fun m hm => hS_shift m (Finset.mem_filter.mp hm).1
    have hA_rel : ∀ m ∈ A,
        MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den pair.1) ≠ 0 ∧
        MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] (den pair.2) ≠ 0 ∧
        MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] (num pair.2) /
          MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] (den pair.2) -
        MvPolynomial.eval ![j0PtX G m, j0PtY G m] (num pair.1) /
          MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den pair.1) = (s : ZMod p) := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have h1 : strip m = pair.1 := congrArg Prod.fst hmf.2
      have h2 : strip (m + s) = pair.2 := congrArg Prod.snd hmf.2
      have hr := hrel m hmf.1
      rwa [h1, h2] at hr
    exact j0_cross_shift_pair_card_le hp5 hn_prime hn3 hord hs1 hsn
      (num pair.1) (den pair.1) (num pair.2) (den pair.2)
      (le_trans (le_max_left _ _) (hdeg pair.1))
      (le_trans (le_max_right _ _) (hdeg pair.1))
      (le_trans (le_max_left _ _) (hdeg pair.2))
      (le_trans (le_max_right _ _) (hdeg pair.2))
      (s : ZMod p) (hnondeg pair hpair) A hA_sub hA_shift hA_rel
  have hle : S.card ≤ T * (12 * D + 2) := by
    calc S.card
        = ∑ pair ∈ S.image τ, (S.filter fun m => τ m = pair).card := hpart
      _ ≤ ∑ _pair ∈ S.image τ, (12 * D + 2) := Finset.sum_le_sum hpiece
      _ = (S.image τ).card * (12 * D + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ T * (12 * D + 2) := Nat.mul_le_mul_right _ hT
  refine ⟨hle, fun hT1 => ?_⟩
  have hlt : S.card < 12 * T * (D + 1) := by
    have hexp1 : T * (12 * D + 2) = 12 * T * D + 2 * T := by ring
    have hexp2 : 12 * T * (D + 1) = 12 * T * D + 12 * T := by ring
    omega
  have hq : 12 * T * (S.card / (12 * T)) ≤ S.card := Nat.mul_div_le _ _
  have hlt' : S.card / (12 * T) < D + 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hq hlt)
  omega

/-! ### 3B. Automatic Non-Degeneracy via `RationalHalfFloor.generic_shift_transcendental` & `secp256k1` Anti-Coherence Milestones -/

private theorem eval₂_curveReduce_eq {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) {x y : L} (hcurve : y ^ 2 = x ^ 3 + φ b) :
    MvPolynomial.eval₂ φ ![x, y] P =
      (curveReduceA b P).eval₂ φ x + y * (curveReduceB b P).eval₂ φ x := by
  rw [MvPolynomial.eval₂_eq', curveReduceA, curveReduceB, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ (m 0) * y ^ (m 1) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  have hdiv : m 1 = 2 * (m 1 / 2) + m 1 % 2 := (Nat.div_add_mod (m 1) 2).symm
  have hypow : y ^ (m 1) = (x ^ 3 + φ b) ^ (m 1 / 2) * y ^ (m 1 % 2) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, hcurve]
  rw [hypow]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp [h0, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_zero, mul_assoc]
  · simp [h1, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_zero]
    ring

/-- **Automatic Non-Degeneracy of Same-Sheet & Additive-Carry Cross-Strip Obstructions on
`secp256k1` (`secp256k1_sameSheet_crossShiftPoly_not_isZeroOnCurve`):**
Powered directly by `RationalHalfFloor.generic_shift_transcendental` and non-anomalousness `n ≠ p`:
for ANY `P₀, Q₀ ∈ 𝔽_p[X, Y]` of degree `≤ D` (`¬ IsZeroOnCurve 7 Q₀`), ANY shift `1 ≤ s < n`, and
ANY nonzero residual difference `c ≠ 0` in `ZMod Secp256k1.p`, the cross-strip obstruction
`j0CrossShiftPoly 7 (ptX s) (ptY s) D P₀ Q₀ P₀ Q₀ c` NEVER vanishes identically on `y² = x³ + 7`! -/
theorem secp256k1_sameSheet_crossShiftPoly_not_isZeroOnCurve
    {s D : ℕ} (hs1 : 1 ≤ s) (hsn : s < Secp256k1.n)
    (P₀ Q₀ : MvPolynomial (Fin 2) (ZMod Secp256k1.p))
    (hP₀ : P₀.totalDegree ≤ D) (hQ₀ : Q₀.totalDegree ≤ D)
    (hQ₀_ne : ¬ IsZeroOnCurve (7 : ZMod Secp256k1.p) Q₀)
    {c : ZMod Secp256k1.p} (hc : c ≠ 0) :
    ¬ IsZeroOnCurve (7 : ZMod Secp256k1.p)
      (j0CrossShiftPoly 7 (AlgebraicFloor.ptX s) (AlgebraicFloor.ptY s) D P₀ Q₀ P₀ Q₀ c) := by
  intro hzero
  set K := RationalHalfFloor.K
  set ι := RationalHalfFloor.ι
  obtain ⟨hns_s, hPs, _, _⟩ := AlgebraicFloor.pt_spec hs1 hsn
  have horb := fun m => RationalHalfFloor.generic_shift_transcendental s m
  choose xm ym hnsm hPm htrm using horb
  have htr_eval : ∀ {x : K}, ¬ IsAlgebraic (ZMod Secp256k1.p) x →
      ∀ {q : (ZMod Secp256k1.p)[X]}, q ≠ 0 → q.eval₂ ι x ≠ 0 :=
    fun {_x} hx {q} hq h0 => hx ⟨q, hq, by simpa [Polynomial.aeval_def] using h0⟩
  have htr_ne : ∀ {x : K}, ¬ IsAlgebraic (ZMod Secp256k1.p) x →
      ∀ a : ZMod Secp256k1.p, x ≠ ι a := by
    intro x hx a heq
    have hval := htr_eval hx (Polynomial.X_sub_C_ne_zero a)
    simp [heq] at hval
  have hQ0_ne_K : ∀ m : ℕ, MvPolynomial.eval₂ ι ![xm m, ym m] Q₀ ≠ 0 := by
    intro m h0
    have hcm : ym m ^ 2 = xm m ^ 3 + ι 7 := by
      have heq := (WeierstrassCurve.Affine.equation_iff (W := RationalHalfFloor.E_K) (xm m) (ym m)).mp
        (hnsm m).1
      have ha1 : RationalHalfFloor.E_K.a₁ = 0 := by change ι 0 = 0; exact map_zero ι
      have ha2 : RationalHalfFloor.E_K.a₂ = 0 := by change ι 0 = 0; exact map_zero ι
      have ha3 : RationalHalfFloor.E_K.a₃ = 0 := by change ι 0 = 0; exact map_zero ι
      have ha4 : RationalHalfFloor.E_K.a₄ = 0 := by change ι 0 = 0; exact map_zero ι
      have ha6 : RationalHalfFloor.E_K.a₆ = ι 7 := rfl
      rw [ha1, ha2, ha3, ha4, ha6] at heq
      linear_combination heq
    rw [eval₂_curveReduce_eq ι 7 Q₀ hcm] at h0
    have hnorm_ne : curveNorm (7 : ZMod Secp256k1.p) Q₀ ≠ 0 := curveNorm_ne_zero 7 hQ₀_ne
    have hval_ne := htr_eval (htrm m) hnorm_ne
    apply hval_ne
    unfold curveNorm
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    linear_combination
      ((curveReduceA 7 Q₀).eval₂ ι (xm m) - ym m * (curveReduceB 7 Q₀).eval₂ ι (xm m)) * h0 +
        ((curveReduceB 7 Q₀).eval₂ ι (xm m)) ^ 2 * hcm
  let f : ℕ → K := fun m =>
    MvPolynomial.eval₂ ι ![xm m, ym m] P₀ / MvPolynomial.eval₂ ι ![xm m, ym m] Q₀
  have hstep : ∀ m : ℕ, f (m + 1) = f m + ι c := by
    intro m
    have ha1 : RationalHalfFloor.E_K.a₁ = 0 := by change ι 0 = 0; exact map_zero ι
    have ha2 : RationalHalfFloor.E_K.a₂ = 0 := by change ι 0 = 0; exact map_zero ι
    have ha3 : RationalHalfFloor.E_K.a₃ = 0 := by change ι 0 = 0; exact map_zero ι
    have ha4 : RationalHalfFloor.E_K.a₄ = 0 := by change ι 0 = 0; exact map_zero ι
    have ha6 : RationalHalfFloor.E_K.a₆ = ι 7 := rfl
    have hcm : ym m ^ 2 = xm m ^ 3 + ι 7 := by
      have heq := (WeierstrassCurve.Affine.equation_iff (W := RationalHalfFloor.E_K) (xm m) (ym m)).mp
        (hnsm m).1
      rw [ha1, ha2, ha3, ha4, ha6] at heq
      linear_combination heq
    have hxne : xm m ≠ ι (AlgebraicFloor.ptX s) := htr_ne (htrm m) (AlgebraicFloor.ptX s)
    have hdx_ne : xm m - ι (AlgebraicFloor.ptX s) ≠ 0 := sub_ne_zero.mpr hxne
    have hns_sK : RationalHalfFloor.E_K.Nonsingular
        (ι (AlgebraicFloor.ptX s)) (ι (AlgebraicFloor.ptY s)) :=
      (Secp256k1.affCurve.baseChange_nonsingular (A := ZMod Secp256k1.p) (B := K)
        (f := Algebra.ofId (ZMod Secp256k1.p) K) (RingHom.injective ι)
        (AlgebraicFloor.ptX s) (AlgebraicFloor.ptY s)).mpr hns_s
    obtain ⟨hns_next, hadd_coords⟩ := j0_weierstrass_add_shiftPoly_coords ι RationalHalfFloor.E_K
      ha1 ha2 ha3 ha4 ha6 (hnsm m) hns_sK hxne
    have hRK_eq : RationalHalfFloor.liftPt (s • Secp256k1.G) =
        WeierstrassCurve.Affine.Point.some
          (ι (AlgebraicFloor.ptX s)) (ι (AlgebraicFloor.ptY s)) hns_sK := by
      rw [hPs]; rfl
    have hsome_eq : WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1)) =
        WeierstrassCurve.Affine.Point.some
          (MvPolynomial.eval₂ ι ![xm m, ym m]
            (shiftNx 7 (AlgebraicFloor.ptX s) (AlgebraicFloor.ptY s)) /
            (xm m - ι (AlgebraicFloor.ptX s)) ^ 2)
          (MvPolynomial.eval₂ ι ![xm m, ym m]
            (shiftNy 7 (AlgebraicFloor.ptX s) (AlgebraicFloor.ptY s)) /
            (xm m - ι (AlgebraicFloor.ptX s)) ^ 3) hns_next := by
      have hadd_pt : RationalHalfFloor.P_gen + (m + 1) • RationalHalfFloor.liftPt (s • Secp256k1.G) =
          (RationalHalfFloor.P_gen + m • RationalHalfFloor.liftPt (s • Secp256k1.G)) +
            RationalHalfFloor.liftPt (s • Secp256k1.G) := by
        rw [succ_nsmul, add_assoc]
      rw [← hPm (m + 1), hadd_pt, hPm m, hRK_eq]
      exact hadd_coords
    have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsome_eq
    have hPhi0 : MvPolynomial.eval₂ ι ![xm m, ym m]
        (j0CrossShiftPoly 7 (AlgebraicFloor.ptX s) (AlgebraicFloor.ptY s) D P₀ Q₀ P₀ Q₀ c) = 0 := by
      rw [eval₂_curveReduce_eq ι 7 _ hcm, hzero.1, hzero.2]; simp
    unfold j0CrossShiftPoly at hPhi0
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_C] at hPhi0
    rw [eval₂_j0ShiftPoly ι 7 _ _ hP₀ (y := ym m) hxne,
      eval₂_j0ShiftPoly ι 7 _ _ hQ₀ (y := ym m) hxne, ← hcoords.1, ← hcoords.2] at hPhi0
    have hfac : (xm m - ι (AlgebraicFloor.ptX s)) ^ (3 * D) *
        (MvPolynomial.eval₂ ι ![xm (m + 1), ym (m + 1)] P₀ * MvPolynomial.eval₂ ι ![xm m, ym m] Q₀ -
          MvPolynomial.eval₂ ι ![xm (m + 1), ym (m + 1)] Q₀ *
            (MvPolynomial.eval₂ ι ![xm m, ym m] P₀ + ι c * MvPolynomial.eval₂ ι ![xm m, ym m] Q₀)) = 0 := by
      linear_combination hPhi0
    have hinner := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hdx_ne)
    have hqm := hQ0_ne_K m
    have hqm1 := hQ0_ne_K (m + 1)
    dsimp only [f]
    field_simp [hqm, hqm1]
    linear_combination hinner
  have htelescope : ∀ m : ℕ, f m = f 0 + (m : K) * ι c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hstep m, ih, Nat.cast_succ]; ring
  have hperiod : ∀ M : ℕ, M • (s • Secp256k1.G) = 0 → (M : ZMod Secp256k1.p) * c = 0 := by
    intro M hMG
    have hMRK : M • RationalHalfFloor.liftPt (s • Secp256k1.G) = 0 := by
      rw [← map_nsmul, hMG, map_zero]
    have hPM0 : WeierstrassCurve.Affine.Point.some (xm M) (ym M) (hnsm M) =
        WeierstrassCurve.Affine.Point.some (xm 0) (ym 0) (hnsm 0) := by
      rw [← hPm M, ← hPm 0, hMRK, zero_nsmul]
    have hxy := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hPM0
    have hfM0 : f M = f 0 := by dsimp only [f]; rw [hxy.1, hxy.2]
    have htel := htelescope M
    rw [hfM0] at htel
    have hmul0 : (M : K) * ι c = 0 := add_left_cancel (a := f 0) (by rw [← htel, add_zero])
    have hcast_eq : (M : K) * ι c = ι ((M : ZMod Secp256k1.p) * c) := by
      rw [map_mul, map_natCast]
    rw [hcast_eq] at hmul0
    exact (RingHom.injective ι) (hmul0.trans (map_zero ι).symm)
  have hn_sG : Secp256k1.n • (s • Secp256k1.G) = 0 := by
    rw [← mul_nsmul', mul_comm, mul_nsmul', Secp256k1.n_nsmul_G, nsmul_zero]
  have hzp : (Secp256k1.n : ZMod Secp256k1.p) * c = 0 := hperiod Secp256k1.n hn_sG
  have hn_ne0 : (Secp256k1.n : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ Secp256k1.n := (ZMod.natCast_eq_zero_iff Secp256k1.n Secp256k1.p).mp h0
    have hlt : Secp256k1.n < Secp256k1.p := by decide
    have hpos : 0 < Secp256k1.n := by decide
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  exact (mul_ne_zero hn_ne0 hc) hzp

/-- **Carry-Bounded Shared-Sheet Cross-Strip Theorem on `secp256k1` (`B = 2^{256}` Strips, ZERO
`¬ IsZeroOnCurve` Hypothesis Needed!):**
Even with **`B = 2^{256}` distinct strips** (`R_r(x, y) = P₀(x, y) / Q₀(x, y) + offset(r)` with
`2^{256}` distinct per-strip constants!), if for a shift `1 ≤ s < n` on `S` of size `M`, the
cross-strip carry/offset jump `δ(m) := offset(strip (m + s)) - offset(strip m)` takes at most `T`
values, none equal to `(s : ZMod p)`:
1. **`S.card ≤ T * (12 * D + 2)`** and **`1 ≤ T → S.card / (12 * T) ≤ D`**;
2. On `M = Secp256k1.n - 2`: **`T = 1 → 2 ^ 252 < D`**, **`T = 2 ^ 60 → 2 ^ 190 < D`**! -/
theorem secp256k1_carryBounded_sharedSheet_cross_strip_floor
    {ι : Type*} [DecidableEq ι]
    (strip : ℕ → ι) (offset : ι → ZMod Secp256k1.p)
    (P₀ Q₀ : MvPolynomial (Fin 2) (ZMod Secp256k1.p))
    {s T : ℕ} (hs1 : 1 ≤ s) (hsn : s < Secp256k1.n)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (Secp256k1.n - 1))
    (hS_shift : ∀ m ∈ S, m + s < Secp256k1.n)
    (hT : (S.image fun m => offset (strip (m + s)) - offset (strip m)).card ≤ T)
    (hjump_ne : ∀ m ∈ S, offset (strip (m + s)) - offset (strip m) ≠ (s : ZMod Secp256k1.p))
    (hmatch : ∀ m ∈ S,
      MvPolynomial.eval ![AlgebraicFloor.ptX m, AlgebraicFloor.ptY m] Q₀ ≠ 0 ∧
      MvPolynomial.eval ![AlgebraicFloor.ptX (m + s), AlgebraicFloor.ptY (m + s)] Q₀ ≠ 0 ∧
      (MvPolynomial.eval ![AlgebraicFloor.ptX (m + s), AlgebraicFloor.ptY (m + s)] P₀ /
        MvPolynomial.eval ![AlgebraicFloor.ptX (m + s), AlgebraicFloor.ptY (m + s)] Q₀ +
          offset (strip (m + s))) -
      (MvPolynomial.eval ![AlgebraicFloor.ptX m, AlgebraicFloor.ptY m] P₀ /
        MvPolynomial.eval ![AlgebraicFloor.ptX m, AlgebraicFloor.ptY m] Q₀ +
          offset (strip m)) = (s : ZMod Secp256k1.p)) :
    let D := max P₀.totalDegree Q₀.totalDegree
    S.card ≤ T * (12 * D + 2) ∧ (1 ≤ T → S.card / (12 * T) ≤ D) := by
  classical
  dsimp only
  set D := max P₀.totalDegree Q₀.totalDegree
  by_cases hS_empty : S = ∅
  · subst hS_empty; simp
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
  have hQ0_ne : ¬ IsZeroOnCurve (7 : ZMod Secp256k1.p) Q₀ := by
    intro h0
    obtain ⟨m₀, hm₀⟩ := hS_ne
    have hi := Finset.mem_Icc.mp (hS_sub hm₀)
    obtain ⟨_, _, _, hcurve⟩ := AlgebraicFloor.pt_spec hi.1 (by omega)
    have hq0 := eval_eq_zero_of_isZeroOnCurve h0 hcurve
    exact (hmatch m₀ hm₀).1 hq0
  let δ : ℕ → ZMod Secp256k1.p := fun m => offset (strip (m + s)) - offset (strip m)
  have hpart : S.card = ∑ d ∈ S.image δ, (S.filter fun m => δ m = d).card := by
    have hbi : S = (S.image δ).biUnion fun d => S.filter fun m => δ m = d := by
      ext m
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hm => ⟨δ m, ⟨m, hm, rfl⟩, hm, rfl⟩, fun ⟨_, _, hm, _⟩ => hm⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro d₁ _ d₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hpiece : ∀ d ∈ S.image δ, (S.filter fun m => δ m = d).card ≤ 12 * D + 2 := by
    intro d hd
    obtain ⟨m₀, hm₀S, rfl⟩ := Finset.mem_image.mp hd
    have hcd : (s : ZMod Secp256k1.p) - δ m₀ ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hjump_ne m₀ hm₀S))
    have hnondeg := secp256k1_sameSheet_crossShiftPoly_not_isZeroOnCurve hs1 hsn P₀ Q₀
      (le_max_left _ _) (le_max_right _ _) hQ0_ne hcd
    rcases secp256k1_j0Pt_eq_pt hs1 hsn with ⟨hxs, hys⟩
    rw [← hxs, ← hys] at hnondeg
    set A := S.filter fun m => δ m = δ m₀
    have hA_sub : A ⊆ Finset.Icc 1 (Secp256k1.n - 1) :=
      Finset.Subset.trans (Finset.filter_subset _ _) hS_sub
    have hA_shift : ∀ m ∈ A, m + s < Secp256k1.n := fun m hm => hS_shift m (Finset.mem_filter.mp hm).1
    have hA_rel : ∀ m ∈ A,
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m] Q₀ ≠ 0 ∧
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G (m + s),
          j0PtY (b := 7) Secp256k1.G (m + s)] Q₀ ≠ 0 ∧
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G (m + s),
          j0PtY (b := 7) Secp256k1.G (m + s)] P₀ /
          MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G (m + s),
            j0PtY (b := 7) Secp256k1.G (m + s)] Q₀ -
        MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m] P₀ /
          MvPolynomial.eval ![j0PtX (b := 7) Secp256k1.G m, j0PtY (b := 7) Secp256k1.G m] Q₀ =
          (s : ZMod Secp256k1.p) - δ m₀ := by
      intro m hm
      have hmf := Finset.mem_filter.mp hm
      have hi := Finset.mem_Icc.mp (hS_sub hmf.1)
      have hms := hS_shift m hmf.1
      rcases secp256k1_j0Pt_eq_pt hi.1 (by omega) with ⟨hxm, hym⟩
      rcases secp256k1_j0Pt_eq_pt (m := m + s) (by omega) hms with ⟨hxms, hyms⟩
      rcases hmatch m hmf.1 with ⟨hq1, hq2, hdiff⟩
      rw [hxm, hym, hxms, hyms]
      refine ⟨hq1, hq2, ?_⟩
      have hdm : offset (strip (m + s)) - offset (strip m) = δ m₀ := hmf.2
      linear_combination hdiff - hdm
    exact j0_cross_shift_pair_card_le (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
      (G := Secp256k1.G) (by decide) Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G
      hs1 hsn P₀ Q₀ P₀ Q₀ (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
      ((s : ZMod Secp256k1.p) - δ m₀) hnondeg A hA_sub hA_shift hA_rel
  have hle : S.card ≤ T * (12 * D + 2) := by
    calc S.card
        = ∑ d ∈ S.image δ, (S.filter fun m => δ m = d).card := hpart
      _ ≤ ∑ _d ∈ S.image δ, (12 * D + 2) := Finset.sum_le_sum hpiece
      _ = (S.image δ).card * (12 * D + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ T * (12 * D + 2) := Nat.mul_le_mul_right _ hT
  refine ⟨hle, fun hT1 => ?_⟩
  have hlt : S.card < 12 * T * (D + 1) := by
    have hexp1 : T * (12 * D + 2) = 12 * T * D + 2 * T := by ring
    have hexp2 : 12 * T * (D + 1) = 12 * T * D + 12 * T := by ring
    omega
  have hq : 12 * T * (S.card / (12 * T)) ≤ S.card := Nat.mul_div_le _ _
  have hlt' : S.card / (12 * T) < D + 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hq hlt)
  omega

/-- **Concrete `secp256k1` Cross-Strip Shift-Coherence & Anti-Coherence Milestones
(`secp256k1_cross_strip_coherence_milestones`):**
1. **Linear Shift-Coherence Floors (`T = 1 → 2 ^ 252 < D`, `T = 2 ^ 60 → 2 ^ 190 < D`, and
   `∀ 1 ≤ T ≤ 2 ^ 125, 2 ^ 252 < T * D`):**
   Whenever `Secp256k1.n - 2 ≤ T * (12 * D + 2)` (proved above by `cross_strip_coherence_deg_floor`
   and `secp256k1_carryBounded_sharedSheet_cross_strip_floor` even with `B = 2 ^ 256` strips!):
   * `T = 1 → 2 ^ 252 < D`;
   * `T = 2 ^ 60 → 2 ^ 192 < D` (hence **`2 ^ 190 < D`**!);
   * `1 ≤ T ≤ 2 ^ 125 → 2 ^ 252 < T * D`!
2. **Unconditional Arbitrary-Branch Anti-Coherence Theorem (ZERO non-degeneracy hypothesis!):**
   Even for an arbitrary `FullBitRoutedRatBank Secp256k1.p (2 ^ 256)` (`B = 2 ^ 256` strips,
   allowing arbitrary shift-equivalent branches!), if for some shift `1 ≤ s < n` on
   `S = Finset.Icc 1 (Secp256k1.n - 2)` the transition pair `(r(m), r(m + s))` falls into
   `T ≤ 2 ^ 125` classes, then **`2 ^ 252 < T ^ 2 * D`** STILL holds unconditionally — formally
   pinning down that escaping past `k = 128` forces **anti-coherent (`> 2 ^ 125` unrelated
   transition pairs)** cross-strip behavior! -/
theorem secp256k1_cross_strip_coherence_milestones :
    (∀ D : ℕ, Secp256k1.n - 2 ≤ 1 * (12 * D + 2) → 2 ^ 252 < D) ∧
    (∀ D : ℕ, Secp256k1.n - 2 ≤ 2 ^ 60 * (12 * D + 2) → 2 ^ 192 < D ∧ 2 ^ 190 < D) ∧
    (∀ T D : ℕ, 1 ≤ T → T ≤ 2 ^ 125 → Secp256k1.n - 2 ≤ T * (12 * D + 2) → 2 ^ 252 < T * D) ∧
    (∀ (C : FullBitRoutedRatBank Secp256k1.p (2 ^ 256)) (s T : ℕ),
      T ≤ 2 ^ 125 →
      ((Finset.Icc 1 (Secp256k1.n - 2)).image fun m =>
        (C.route (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
         C.route (AlgebraicFloor.ptX (m + s), AlgebraicFloor.ptY (m + s)))).card ≤ T →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 252 < T ^ 2 * C.maxDeg) := by
  have hTD : ∀ T D : ℕ, T ≤ 2 ^ 125 → Secp256k1.n - 2 ≤ T * (12 * D + 2) → 2 ^ 252 < T * D := by
    intro T D hT hb
    by_contra hle; push Not at hle
    have h1 : T * (12 * D + 2) ≤ 12 * 2 ^ 252 + 2 * 2 ^ 125 := by
      calc T * (12 * D + 2) = 12 * (T * D) + 2 * T := by ring
        _ ≤ 12 * 2 ^ 252 + 2 * 2 ^ 125 := by gcongr
    have hcontra : 12 * 2 ^ 252 + 2 * 2 ^ 125 < Secp256k1.n - 2 := by decide
    omega
  refine ⟨fun D hb => by simpa using hTD 1 D (by decide) hb,
    fun D hb => ?_,
    fun T D _ hT hb => hTD T D hT hb,
    fun C s T hT htrans hC => ?_⟩
  · have hprod := hTD (2 ^ 60) D (by decide) hb
    have h192 : 2 ^ 192 < D := by
      by_contra hle; push Not at hle
      have hmul : 2 ^ 60 * D ≤ 2 ^ 60 * 2 ^ 192 := Nat.mul_le_mul_left _ hle
      have hEq : 2 ^ 60 * 2 ^ 192 = 2 ^ 252 := by decide
      omega
    have h190 : 2 ^ 190 < D := lt_trans (by decide : 2 ^ 190 < 2 ^ 192) h192
    exact ⟨h192, h190⟩
  · set Ω := Finset.Icc 1 (Secp256k1.n - 2)
    let sig : ℕ → Fin (2 ^ 256) := fun m => C.route (j0PtX (b := 7) Secp256k1.G m,
      j0PtY (b := 7) Secp256k1.G m)
    have hsig_card : (Ω.image sig).card ≤ T := by
      let pairFn : ℕ → Fin (2 ^ 256) × Fin (2 ^ 256) := fun m =>
        (C.route (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
         C.route (AlgebraicFloor.ptX (m + s), AlgebraicFloor.ptY (m + s)))
      have hsub : Ω.image sig ⊆ (Ω.image pairFn).image Prod.fst := by
        intro r hr
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
        have hi := Finset.mem_Icc.mp hm
        rcases secp256k1_j0Pt_eq_pt hi.1 (by omega) with ⟨hx, hy⟩
        exact Finset.mem_image.mpr ⟨pairFn m, Finset.mem_image.mpr ⟨m, hm, rfl⟩,
          by simp [sig, pairFn, hx, hy]⟩
      calc (Ω.image sig).card
          ≤ ((Ω.image pairFn).image Prod.fst).card := Finset.card_le_card hsub
        _ ≤ (Ω.image pairFn).card := Finset.card_image_le
        _ ≤ T := htrans
    have hΩ_sub : Ω ⊆ Finset.Icc 1 (Secp256k1.n - 1) := fun m hm => by
      have hi := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨hi.1, by omega⟩
    have hmatch : ∀ m ∈ Ω, J0RatMatchesAt (b := 7) Secp256k1.G (C.num (sig m)) (C.den (sig m)) m := by
      intro m hm
      have hi := Finset.mem_Icc.mp hm
      rcases secp256k1_j0Pt_eq_pt hi.1 (by omega) with ⟨hx, hy⟩
      have hev := (C.evalOpt_eq_some_iff _ _ _).mp (hC m hi.1 (by omega))
      unfold J0RatMatchesAt
      dsimp only [sig]
      rw [hx, hy]
      exact hev
    have hreg := (j0_region_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
      (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
      secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide)
      Ω hΩ_sub sig T C.maxDeg hsig_card C.num C.den
      (fun r _ => C.branch_maxDeg_le r) hmatch).2 (by decide)
    have hΩ_card : Ω.card = Secp256k1.n - 2 := by rw [Nat.card_Icc]; omega
    rw [hΩ_card] at hreg
    have hpeel : (Secp256k1.n - 1 - 1) * (Secp256k1.n - 1 - 1 - T) ≤
        2 * T ^ 2 * (Secp256k1.n - 1) * (6 * C.maxDeg + 2) := by
      have h1 : Secp256k1.n - 1 - 1 = Secp256k1.n - 2 := by omega
      rwa [h1]
    exact secp256k1_deg_floor_of_peeled_region_bound (E := 1) (by decide) hT hpeel

end Pillar3CrossStripCoherence

/-! ## Section 4 (Pillar 4): Middle-Waist (`k = 128`) Diagnosis, Paul's Loophole Test, & Unified Capstone -/

section Pillar4WaistLoopholeAndCapstone

/-! ### 4A. Exact Middle-Waist (`k ∈ {126, 127, 128, 129, 130}`) Diagnosis & Bonus `253 / 256` Non-Constancy -/

/-- **Exact Middle-Waist (`k = 128`) Diagnosis (`secp256k1_middle_waist_diagnosis`):**
1. **Bonus Shoulder Non-Constancy (`k = 126` and `k = 130`):** even inside the 5-bit waist,
   `k = 126` (`R = 2^126`) and `k = 130` (`256 - k = 126`) STILL unconditionally force
   **`1 ≤ H.maxDeg`** (closing **`253 / 256`** proper bit-split positions against `D = 0`!);
2. **Exact 3-Bit Core Waist `{127, 128, 129}`:** at `k = 128`, BOTH the bottom-remainder split
   (`2^128` strips) AND the top-quotient split (`2^128` intervals) have balanced average size
   `≤ 2^128 - 1`, where `lwSingleStripRatio Secp256k1.n M_r < 1 / 2 < 1` and `D = 0` vacuously
   satisfies the single-strip inequality in BOTH directions! -/
theorem secp256k1_middle_waist_diagnosis :
    ((Finset.univ : Finset (Fin 256)).filter fun k => min k.val (256 - k.val) ≤ 126).card = 253 ∧
    (∀ H : DualLimbHybridCircuit Secp256k1.p 126, H.side = .lowRem → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      1 ≤ H.maxDeg) ∧
    (∀ H : DualLimbHybridCircuit Secp256k1.p 130, H.side = .highQuot → H.yBits = 0 →
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      1 ≤ H.maxDeg) ∧
    (min 128 (256 - 128) = 128 ∧
      (Secp256k1.n - 1) / 2 ^ 128 + 1 ≤ 2 ^ 128 - 1 ∧
      ∀ M_r : ℕ, M_r ≤ 2 ^ 128 - 1 →
        lwSingleStripRatio Secp256k1.n M_r < 1 / 2 ∧
        M_r * (M_r - 1) ≤ 2 * (Secp256k1.n - 1) * (6 * 0 + 2)) := by
  have h126_contra : 2 ^ (2 * 126 + 1) * (6 * 0 + 2) + 2 ^ 126 < Secp256k1.n - 1 := by decide
  have h253 := (fin_filter_min_le_card (w := 256) (m := 126) (by decide)).1
  refine ⟨h253, ?_, ?_, ⟨by decide, (secp256k1_k128_single_strip_wall.{0}.1 128 le_rfl).2.2,
    fun M_r hM => ⟨(secp256k1_k128_single_strip_wall.{0}.2.1 M_r hM).1,
      (secp256k1_k128_single_strip_wall.{0}.2.1 M_r hM).2.2⟩⟩⟩
  · intro H hs hy hH
    have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
          some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy'⟩
      rw [hx, hy']; exact hH m hm1 hmn
    have hb := (j0_dualLimb_low_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
      (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
      secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) H hs hH').2 (by decide)
    rw [hy, add_zero] at hb
    by_contra h0; push Not at h0
    have hd0 : H.maxDeg = 0 := by omega
    rw [hd0] at hb
    omega
  · intro H hs hy hH
    have hH' : ∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
          some (m : ZMod Secp256k1.p) := fun m hm1 hmn => by
      rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy'⟩
      rw [hx, hy']; exact hH m hm1 hmn
    have hb := (j0_dualLimb_high_bound_sharp (p := Secp256k1.p) (n := Secp256k1.n) (w := 256)
      (b := 7) (G := Secp256k1.G) (by decide) (by decide) (by decide) secp256k1_b7_ne_zero
      Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide)
      H hs hH').2 (by decide)
    rw [hy, add_zero] at hb
    by_contra h0; push Not at h0
    have hd0 : H.maxDeg = 0 := by omega
    rw [hd0] at hb
    omega

/-! ### 4B. Paul's Loophole Test on `DualLimbExprCircuit` & `SharedWireStripCircuit` (`n = p` & Smooth `#E = 6`) -/

/-- Zero-oracle (`oracleCuts = 0, yBits = 0`), `maxDeg = 1`, `maxDepth = 1` `DualLimbExprCircuit`
solving anomalous `n = p` discrete log for **EVERY split position `k : ℕ`** and **EVERY
`side : LimbOracleSide`** (acting on the post-isomorphism additive coordinate `φ(x • G)`). -/
def anomalousDualLimbExprCircuit (p k : ℕ) (side : LimbOracleSide) (g : ZMod p) :
    DualLimbExprCircuit p k where
  side := side
  yBits := 0
  oracleCuts := 0
  cuts := Fin.elim0
  branch := fun _ => .div .varX (.const g)

theorem anomalousDualLimbExprCircuit_maxDepth (p k : ℕ) (side : LimbOracleSide) (g : ZMod p) :
    (anomalousDualLimbExprCircuit p k side g).maxDepth = 1 := by
  unfold DualLimbExprCircuit.maxDepth
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [anomalousDualLimbExprCircuit, RatExpr4.depth]
  · exact Finset.le_sup
      (f := fun b : Fin 0 → Bool => ((anomalousDualLimbExprCircuit p k side g).branch b).depth)
      (Finset.mem_univ Fin.elim0)

theorem anomalousDualLimbExprCircuit_maxDeg {p : ℕ} [Fact p.Prime] (k : ℕ)
    (side : LimbOracleSide) (g : ZMod p) :
    (anomalousDualLimbExprCircuit p k side g).toPolyCircuit.maxDeg = 1 := by
  unfold DualLimbHybridCircuit.maxDeg DualLimbExprCircuit.toPolyCircuit
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [anomalousDualLimbExprCircuit, RatExpr4.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun b : Fin 0 → Bool =>
        max ((anomalousDualLimbExprCircuit p k side g).branch b).toRat.1.totalDegree
          ((anomalousDualLimbExprCircuit p k side g).branch b).toRat.2.totalDegree)
      (Finset.mem_univ Fin.elim0))
    simp [anomalousDualLimbExprCircuit, RatExpr4.toRat]

theorem anomalousDualLimbExprCircuit_evalOpt {p : ℕ} [Fact p.Prime] (k : ℕ)
    (side : LimbOracleSide) (g : ZMod p) (hg : g ≠ 0) (x y : ZMod p) :
    (anomalousDualLimbExprCircuit p k side g).evalOpt x y = some (x * g⁻¹) := by
  simp [DualLimbExprCircuit.evalOpt, anomalousDualLimbExprCircuit, RatExpr4.evalOpt, hg,
    div_eq_mul_inv]

/-- Zero-selector (`B = 1, S = 0`), `effectiveMaxDeg = 1`, `bankDepth = 1`, `combDepth = 0`
`SharedWireStripCircuit` solving anomalous `n = p` discrete log (post-isomorphism coordinate). -/
def anomalousSharedWireCircuit (p : ℕ) (g : ZMod p) : SharedWireStripCircuit p 1 0 where
  strip := fun _ => ⟨0, by decide⟩
  wireCount := 1
  wires := fun _ => .div .varX (.const g)
  selector := fun _ => Fin.elim0
  combine := fun _ => .wire ⟨0, by decide⟩

theorem anomalousSharedWireCircuit_depths (p : ℕ) (g : ZMod p) :
    (anomalousSharedWireCircuit p g).bankDepth = 1 ∧
    (anomalousSharedWireCircuit p g).combDepth = 0 ∧
    (anomalousSharedWireCircuit p g).effectiveMaxDepth = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold SharedWireStripCircuit.bankDepth
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro _ _; simp [anomalousSharedWireCircuit, RatExpr.depth]
    · exact Finset.le_sup
        (f := fun j : Fin 1 => ((anomalousSharedWireCircuit p g).wires j).depth)
        (Finset.mem_univ ⟨0, by decide⟩)
  · apply Nat.le_zero.mp
    unfold SharedWireStripCircuit.combDepth
    rw [Finset.sup_le_iff]; intro _ _; simp [anomalousSharedWireCircuit, WireCombineExpr.depth]
  · unfold SharedWireStripCircuit.effectiveMaxDepth SharedWireStripCircuit.effectiveBranch
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro _ _
      simp [anomalousSharedWireCircuit, WireCombineExpr.subst, RatExpr.depth]
    · exact Finset.le_sup
        (f := fun u : Fin 0 → Bool =>
          ((anomalousSharedWireCircuit p g).combine u).subst
            (anomalousSharedWireCircuit p g).wires |>.depth)
        (Finset.mem_univ Fin.elim0)

theorem anomalousSharedWireCircuit_maxDeg {p : ℕ} [Fact p.Prime] (g : ZMod p) :
    (anomalousSharedWireCircuit p g).effectiveMaxDeg = 1 := by
  unfold SharedWireStripCircuit.effectiveMaxDeg SharedWireStripCircuit.effectiveBranch
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _
    simp [anomalousSharedWireCircuit, WireCombineExpr.subst, RatExpr.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun u : Fin 0 → Bool =>
        max (((anomalousSharedWireCircuit p g).combine u).subst
            (anomalousSharedWireCircuit p g).wires).toRat.1.totalDegree
          (((anomalousSharedWireCircuit p g).combine u).subst
            (anomalousSharedWireCircuit p g).wires).toRat.2.totalDegree)
      (Finset.mem_univ Fin.elim0))
    simp [anomalousSharedWireCircuit, WireCombineExpr.subst, RatExpr.toRat]

theorem anomalousSharedWireCircuit_evalOpt {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : g ≠ 0)
    (x y : ZMod p) :
    (anomalousSharedWireCircuit p g).evalOpt x y = some (x * g⁻¹) := by
  simp [SharedWireStripCircuit.evalOpt, SharedWireStripCircuit.effectiveBranch,
    anomalousSharedWireCircuit, WireCombineExpr.subst, RatExpr.evalOpt, hg, div_eq_mul_inv]

/-- Two-input (`X / Y`), `oracleCuts = 0`, `maxDeg = 1`, `maxDepth = 1` `DualLimbExprCircuit`
solving Smart's non-split `ℤ/p²ℤ` one-clock anomalous lift for EVERY prime `p` and EVERY `k : ℕ`. -/
def smartDualLimbExprCircuit (p k : ℕ) (side : LimbOracleSide) : DualLimbExprCircuit p k where
  side := side
  yBits := 0
  oracleCuts := 0
  cuts := Fin.elim0
  branch := fun _ => .div .varX .varY

theorem smartDualLimbExprCircuit_maxDepth (p k : ℕ) (side : LimbOracleSide) :
    (smartDualLimbExprCircuit p k side).maxDepth = 1 := by
  unfold DualLimbExprCircuit.maxDepth
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [smartDualLimbExprCircuit, RatExpr4.depth]
  · exact Finset.le_sup
      (f := fun b : Fin 0 → Bool => ((smartDualLimbExprCircuit p k side).branch b).depth)
      (Finset.mem_univ Fin.elim0)

theorem smartDualLimbExprCircuit_maxDeg {p : ℕ} [Fact p.Prime] (k : ℕ) (side : LimbOracleSide) :
    (smartDualLimbExprCircuit p k side).toPolyCircuit.maxDeg = 1 := by
  unfold DualLimbHybridCircuit.maxDeg DualLimbExprCircuit.toPolyCircuit
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [smartDualLimbExprCircuit, RatExpr4.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun b : Fin 0 → Bool =>
        max ((smartDualLimbExprCircuit p k side).branch b).toRat.1.totalDegree
          ((smartDualLimbExprCircuit p k side).branch b).toRat.2.totalDegree)
      (Finset.mem_univ Fin.elim0))
    simp [smartDualLimbExprCircuit, RatExpr4.toRat]

theorem smartDualLimbExprCircuit_evalOpt {p : ℕ} [Fact p.Prime] (k : ℕ) (side : LimbOracleSide)
    (x y : ZMod p) (hy : y ≠ 0) :
    (smartDualLimbExprCircuit p k side).evalOpt x y = some (x * y⁻¹) := by
  simp [DualLimbExprCircuit.evalOpt, smartDualLimbExprCircuit, RatExpr4.evalOpt, hy,
    div_eq_mul_inv]

/-- Two-input (`X / Y`), `B = 1, S = 0`, `effectiveMaxDeg = 1`, `bankDepth = 1`, `combDepth = 0`
`SharedWireStripCircuit` solving Smart's non-split `ℤ/p²ℤ` one-clock anomalous lift. -/
def smartSharedWireCircuit (p : ℕ) : SharedWireStripCircuit p 1 0 where
  strip := fun _ => ⟨0, by decide⟩
  wireCount := 1
  wires := fun _ => .div .varX .varY
  selector := fun _ => Fin.elim0
  combine := fun _ => .wire ⟨0, by decide⟩

theorem smartSharedWireCircuit_depths (p : ℕ) :
    (smartSharedWireCircuit p).bankDepth = 1 ∧
    (smartSharedWireCircuit p).combDepth = 0 := by
  refine ⟨?_, ?_⟩
  · unfold SharedWireStripCircuit.bankDepth
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro _ _; simp [smartSharedWireCircuit, RatExpr.depth]
    · exact Finset.le_sup
        (f := fun j : Fin 1 => ((smartSharedWireCircuit p).wires j).depth)
        (Finset.mem_univ ⟨0, by decide⟩)
  · apply Nat.le_zero.mp
    unfold SharedWireStripCircuit.combDepth
    rw [Finset.sup_le_iff]; intro _ _; simp [smartSharedWireCircuit, WireCombineExpr.depth]

theorem smartSharedWireCircuit_maxDeg {p : ℕ} [Fact p.Prime] :
    (smartSharedWireCircuit p).effectiveMaxDeg = 1 := by
  unfold SharedWireStripCircuit.effectiveMaxDeg SharedWireStripCircuit.effectiveBranch
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _
    simp [smartSharedWireCircuit, WireCombineExpr.subst, RatExpr.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun u : Fin 0 → Bool =>
        max (((smartSharedWireCircuit p).combine u).subst
            (smartSharedWireCircuit p).wires).toRat.1.totalDegree
          (((smartSharedWireCircuit p).combine u).subst
            (smartSharedWireCircuit p).wires).toRat.2.totalDegree)
      (Finset.mem_univ Fin.elim0))
    simp [smartSharedWireCircuit, WireCombineExpr.subst, RatExpr.toRat]

theorem smartSharedWireCircuit_evalOpt {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hy : y ≠ 0) :
    (smartSharedWireCircuit p).evalOpt x y = some (x * y⁻¹) := by
  simp [SharedWireStripCircuit.evalOpt, SharedWireStripCircuit.effectiveBranch,
    smartSharedWireCircuit, WireCombineExpr.subst, RatExpr.evalOpt, hy, div_eq_mul_inv]

/-- Explicit `maxDeg = 0`, `maxDepth = 0` `DualLimbExprCircuit 5 2` solving exact ECDLP on smooth
`#E = 6` (`WeakCurveEdge.smoothCurve5`) on **raw affine `(x, y)`**! -/
def smoothCurve5DualLimbExprCircuit : DualLimbExprCircuit 5 2 where
  side := .lowRem
  yBits := 1
  oracleCuts := 3
  cuts := fun j rem ybits =>
    match j with
    | ⟨0, _⟩ => rem.testBit 0
    | ⟨1, _⟩ => rem.testBit 1
    | ⟨2, _⟩ => ybits ⟨0, by decide⟩
  branch := fun s =>
    match s ⟨0, by decide⟩, s ⟨1, by decide⟩, s ⟨2, by decide⟩ with
    | false, false, true => .const 1
    | true, true, true => .const 2
    | false, true, false => .const 3
    | true, true, false => .const 4
    | _, _, _ => .const 5

theorem smoothCurve5DualLimbExprCircuit_maxDepth :
    smoothCurve5DualLimbExprCircuit.maxDepth = 0 := by
  apply Nat.le_zero.mp
  unfold DualLimbExprCircuit.maxDepth
  dsimp only [smoothCurve5DualLimbExprCircuit]
  rw [Finset.sup_le_iff]; intro s _
  cases s ⟨0, by decide⟩ <;> cases s ⟨1, by decide⟩ <;> cases s ⟨2, by decide⟩ <;> rfl

theorem smoothCurve5DualLimbExprCircuit_maxDeg :
    smoothCurve5DualLimbExprCircuit.toPolyCircuit.maxDeg = 0 := by
  apply Nat.le_zero.mp
  unfold DualLimbHybridCircuit.maxDeg DualLimbExprCircuit.toPolyCircuit
  dsimp only [smoothCurve5DualLimbExprCircuit]
  rw [Finset.sup_le_iff]; intro s _
  cases s ⟨0, by decide⟩ <;> cases s ⟨1, by decide⟩ <;> cases s ⟨2, by decide⟩ <;>
    simp [RatExpr4.toRat]

/-- Explicit `B = 5, S = 3, wireCount = 5`, `effectiveMaxDeg = 0`, `bankDepth = 0`, `combDepth = 0`
`SharedWireStripCircuit` solving exact ECDLP on smooth `#E = 6` (`WeakCurveEdge.smoothCurve5`) on
**raw affine `(x, y)`**! -/
def smoothCurve5SharedWireCircuit : SharedWireStripCircuit 5 5 3 where
  strip := fun xy => ⟨xy.2.val, xy.2.val_lt⟩
  wireCount := 5
  wires := fun j =>
    match j.val with
    | 0 => .const 3
    | 1 => .const 1
    | 2 => .const 4
    | 3 => .const 2
    | _ => .const 5
  selector := fun r => fun b => r.val.testBit b.val
  combine := fun u =>
    match u ⟨0, by decide⟩, u ⟨1, by decide⟩, u ⟨2, by decide⟩ with
    | false, false, false => .wire ⟨0, by decide⟩
    | true, false, false => .wire ⟨1, by decide⟩
    | false, true, false => .wire ⟨2, by decide⟩
    | true, true, false => .wire ⟨3, by decide⟩
    | _, _, _ => .wire ⟨4, by decide⟩

theorem smoothCurve5SharedWireCircuit_depths :
    smoothCurve5SharedWireCircuit.bankDepth = 0 ∧
    smoothCurve5SharedWireCircuit.combDepth = 0 ∧
    smoothCurve5SharedWireCircuit.effectiveMaxDepth = 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · apply Nat.le_zero.mp
    unfold SharedWireStripCircuit.combDepth
    rw [Finset.sup_le_iff]; intro u _
    dsimp only [smoothCurve5SharedWireCircuit]
    cases u ⟨0, by decide⟩ <;> cases u ⟨1, by decide⟩ <;> cases u ⟨2, by decide⟩ <;> rfl
  · apply Nat.le_zero.mp
    unfold SharedWireStripCircuit.effectiveMaxDepth SharedWireStripCircuit.effectiveBranch
    rw [Finset.sup_le_iff]; intro u _
    dsimp only [smoothCurve5SharedWireCircuit]
    cases u ⟨0, by decide⟩ <;> cases u ⟨1, by decide⟩ <;> cases u ⟨2, by decide⟩ <;> rfl

theorem smoothCurve5SharedWireCircuit_maxDeg :
    smoothCurve5SharedWireCircuit.effectiveMaxDeg = 0 := by
  apply Nat.le_zero.mp
  unfold SharedWireStripCircuit.effectiveMaxDeg SharedWireStripCircuit.effectiveBranch
  rw [Finset.sup_le_iff]; intro u _
  dsimp only [smoothCurve5SharedWireCircuit]
  cases u ⟨0, by decide⟩ <;> cases u ⟨1, by decide⟩ <;> cases u ⟨2, by decide⟩ <;>
    simp [WireCombineExpr.subst, RatExpr.toRat]

/-- **Paul's Loophole Test for `DualLimbExprCircuit` & `SharedWireStripCircuit`
(`dual_limb_paul_loophole_test`):**
1. **Anomalous `n = p` Collapse (`WeakCurveEdge.anomCurve5`, transparently acting on the
   post-isomorphism additive coordinate `anomCurve5Iso (x • anomG5)`, PLUS Smart's universal
   non-split `ℤ/p²ℤ` lift `PadicTwoClockFloor.oneClockNonSplitExt`):**
   * For **EVERY split position `k : ℕ`** and **EVERY `side : LimbOracleSide`**,
     `anomalousDualLimbExprCircuit 5 k side g5` (and `smartDualLimbExprCircuit p k side`) solve
     exact anomalous discrete log with `oracleCuts = 0`, `yBits = 0`, **`maxDeg = 1`**, and
     **`maxDepth = 1`**!
   * `anomalousSharedWireCircuit 5 g5` (and `smartSharedWireCircuit p`) solve exact anomalous
     discrete log with `B = 1`, `S = 0`, **`effectiveMaxDeg = 1`**, **`bankDepth = 1`**,
     **`combDepth = 0`**!
2. **Smooth `#E = 6` Collapse (`WeakCurveEdge.smoothCurve5`, on RAW affine `(x, y)`):**
   * `smoothCurve5DualLimbExprCircuit` (`maxDeg = 0`, `maxDepth = 0`) AND
     `smoothCurve5SharedWireCircuit` (`effectiveMaxDeg = 0`, `bankDepth = 0`, `combDepth = 0`)
     BOTH solve exact ECDLP directly on raw affine `(x, y)`! -/
theorem dual_limb_paul_loophole_test :
    -- (1) Anomalous n = p collapse (Smart's universal lift + anomCurve5 post-iso coord, EVERY k, 0 oracle bits)
    ((∀ {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (side : LimbOracleSide),
        let ext := PadicTwoClockFloor.oneClockNonSplitExt hp.out
        ¬ ext.Splits ∧
        (smartDualLimbExprCircuit p k side).toPolyCircuit.maxDeg = 1 ∧
        (smartDualLimbExprCircuit p k side).maxDepth = 1 ∧
        (smartSharedWireCircuit p).effectiveMaxDeg = 1 ∧
        (smartSharedWireCircuit p).bankDepth = 1 ∧
        ∀ (gLift : ZMod (p ^ 2)), ext.π gLift ≠ 0 →
          ∀ (m : ZMod p) (pLift : ZMod (p ^ 2)),
            ext.π pLift = m • ext.π gLift →
              (smartDualLimbExprCircuit p k side).evalOpt
                (PadicTwoClockFloor.smartExtract ext pLift)
                (PadicTwoClockFloor.smartExtract ext gLift) = some m ∧
              (smartSharedWireCircuit p).evalOpt
                (PadicTwoClockFloor.smartExtract ext pLift)
                (PadicTwoClockFloor.smartExtract ext gLift) = some m) ∧
      (let g5 := WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5;
        WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
        Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
        (∀ (k : ℕ) (side : LimbOracleSide),
          (anomalousDualLimbExprCircuit 5 k side g5).oracleCuts = 0 ∧
          (anomalousDualLimbExprCircuit 5 k side g5).yBits = 0 ∧
          (anomalousDualLimbExprCircuit 5 k side g5).toPolyCircuit.maxDeg = 1 ∧
          (anomalousDualLimbExprCircuit 5 k side g5).maxDepth = 1 ∧
          ∀ (x : ℕ) (y : ZMod 5),
            (anomalousDualLimbExprCircuit 5 k side g5).evalOpt
              (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5)) ∧
        ((anomalousSharedWireCircuit 5 g5).effectiveMaxDeg = 1 ∧
          (anomalousSharedWireCircuit 5 g5).bankDepth = 1 ∧
          (anomalousSharedWireCircuit 5 g5).combDepth = 0 ∧
          ∀ (x : ℕ) (y : ZMod 5),
            (anomalousSharedWireCircuit 5 g5).evalOpt
              (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5)))) ∧
    -- (2) Smooth #E = 6 collapse on RAW affine (x, y) (maxDeg = 0, maxDepth = 0)
    (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
      smoothCurve5DualLimbExprCircuit.toPolyCircuit.maxDeg = 0 ∧
      smoothCurve5DualLimbExprCircuit.maxDepth = 0 ∧
      smoothCurve5SharedWireCircuit.effectiveMaxDeg = 0 ∧
      smoothCurve5SharedWireCircuit.bankDepth = 0 ∧
      smoothCurve5SharedWireCircuit.combDepth = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < 6 →
        ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
          m • WeakCurveEdge.smoothG5 = .some x y hns ∧
          smoothCurve5DualLimbExprCircuit.evalOpt x y = some (m : ZMod 5) ∧
          smoothCurve5SharedWireCircuit.evalOpt x y = some (m : ZMod 5)) := by
  rcases lsb_strip_bridge_paul_loophole_test with ⟨⟨hsmart, ⟨hΔ, hcard, _, _, _, _, _⟩⟩,
    ⟨hscard, _, _, _, _, hseval⟩⟩
  have hw := WeakCurveEdge.weak_anomalous_curve_witness
  have hφG : WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5 ≠ 0 :=
    (WeakCurveEdge.anomalous_group_dlog_via_iso WeakCurveEdge.anomCurve5Iso
      WeakCurveEdge.anomG5 WeakCurveEdge.anomG5_ne_zero 0 0 (by simp)).1
  constructor
  · constructor
    · intro p hp k side
      have h3 := @hsmart p hp
      refine ⟨h3.1, smartDualLimbExprCircuit_maxDeg k side, smartDualLimbExprCircuit_maxDepth p k side,
        smartSharedWireCircuit_maxDeg, (smartSharedWireCircuit_depths p).1, ?_⟩
      intro gLift hG m pLift hP
      have hne : PadicTwoClockFloor.smartExtract
          (PadicTwoClockFloor.oneClockNonSplitExt hp.out) gLift ≠ 0 := by
        rw [PadicTwoClockFloor.smartExtract_oneClockNonSplitExt hp.out gLift]
        exact hG
      have hrec := (PadicTwoClockFloor.padic_two_clock_dichotomy.{0} hp.out).1.2 gLift hG m pLift hP
      exact ⟨by rw [smartDualLimbExprCircuit_evalOpt k side _ _ hne, hrec],
        by rw [smartSharedWireCircuit_evalOpt _ _ hne, hrec]⟩
    · refine ⟨hΔ, hcard, fun k side => ⟨rfl, rfl, anomalousDualLimbExprCircuit_maxDeg k side _,
          anomalousDualLimbExprCircuit_maxDepth 5 k side _, fun x y => ?_⟩,
        ⟨anomalousSharedWireCircuit_maxDeg _, (anomalousSharedWireCircuit_depths 5 _).1,
          (anomalousSharedWireCircuit_depths 5 _).2.1, fun x y => ?_⟩⟩
      · rw [anomalousDualLimbExprCircuit_evalOpt k side _ hφG, hw.2.2.2 x]
      · rw [anomalousSharedWireCircuit_evalOpt _ hφG, hw.2.2.2 x]
  · refine ⟨hscard, smoothCurve5DualLimbExprCircuit_maxDeg, smoothCurve5DualLimbExprCircuit_maxDepth,
      smoothCurve5SharedWireCircuit_maxDeg, smoothCurve5SharedWireCircuit_depths.1,
      smoothCurve5SharedWireCircuit_depths.2.1, ?_⟩
    intro m hm1 hm6
    obtain ⟨x, y, hns, hpt, hfb, _, _⟩ := hseval m hm1 hm6
    refine ⟨x, y, hns, hpt, ?_⟩
    have hcurve : y ^ 2 = x ^ 3 + 7 := (WeakCurveEdge.smoothCurve5_equation_iff x y).mp hns.1
    have hall : ∀ (x' y' : ZMod 5), y' ^ 2 = x' ^ 3 + 7 →
        (x' = 4 ∧ y' = 1) ∨ (x' = 3 ∧ y' = 3) ∨ (x' = 2 ∧ y' = 0) ∨
        (x' = 3 ∧ y' = 2) ∨ (x' = 4 ∧ y' = 4) := by decide
    have hcheck : ∀ (x₀ y₀ : ZMod 5) (m₀ : ℕ),
        x = x₀ → y = y₀ → smoothCurve5FullBitCircuit.evalOpt x₀ y₀ = some (m : ZMod 5) →
        smoothCurve5FullBitCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5DualLimbExprCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5SharedWireCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
        smoothCurve5DualLimbExprCircuit.evalOpt x y = some (m : ZMod 5) ∧
        smoothCurve5SharedWireCircuit.evalOpt x y = some (m : ZMod 5) := by
      intro x₀ y₀ m₀ hx hy hm_eq hm₀_eq hd hs
      subst hx; subst hy
      have hcast : (m₀ : ZMod 5) = (m : ZMod 5) := Option.some.inj (hm₀_eq.symm.trans hm_eq)
      rw [← hcast]
      exact ⟨hd, hs⟩
    rcases hall x y hcurve with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcheck 4 1 1 rfl rfl hfb (by decide) (by decide) (by decide)
    · exact hcheck 3 3 2 rfl rfl hfb (by decide) (by decide) (by decide)
    · exact hcheck 2 0 3 rfl rfl hfb (by decide) (by decide) (by decide)
    · exact hcheck 3 2 4 rfl rfl hfb (by decide) (by decide) (by decide)
    · exact hcheck 4 4 5 rfl rfl hfb (by decide) (by decide) (by decide)

/-! ### 4C. Wave 22 Unified Capstone (`dual_limb_and_cross_strip_master_theorem`) -/

/-- **Wave 22 Unified Capstone — Dual `LSB`/`MSB` Limb-Splitting Bridge (`251 / 256` Splits Closed)
& Shared-Wire / Shift-Coherent Cross-Strip Floors (`dual_limb_and_cross_strip_master_theorem`):**
Unites all four mathematical pillars into a single kernel-verified theorem:
1. **Pillar 1 (`251 / 256` `secp256k1` & `379 / 384` `secp384k1` Dual-Limb Closure):**
   * Exact zero-degree-inflation linearization `highLimbLinearize` / `lowLimbLinearize`;
   * **251 of 256** split positions in `Fin 256` (EVERY `k ∈ Fin 257` outside `{126..130}`) force
     `2 ^ (252 - 2 * min k (256 - k)) < D`, `5 ≤ D`, and `3 ≤ depth` (with `k = 131 → 5 ≤ D`,
     `k = 160 → 2^60 < D`, `k = 200 → 2^140 < D, 141 ≤ depth`, `k = 250 → 2^240 < D, 241 ≤ depth`);
   * **379 of 384** split positions closed across ALL FIVE 384-bit `secp384k1` candidates!
2. **Pillar 2 (Multi-Limb 4×64-Bit CPU Words & Shared-Wire Cross-Strip Circuits Past `B = 2^{128}`):**
   * 3-limb outer-split & 4×64-bit CPU word floors (`k = 64` & `k = 192 → 2^{124} < D, 125 ≤ depth`,
     outer `32 + 32 → 2^{124} < D`, outer `60 + 60 → 2^{12} < D`, and BOTH outer 64-bit CPU words
     on `secp384k1 → 2^{124} < D`);
   * `SharedWireStripCircuit`: independent of `B` (holds at `B = 2^{256}` and `B = 2^{512}`!),
     `S ≤ 125` selector bits (or `C ≤ 2^{125}` effective recipes) force `2^{252} < C^2 * D` and
     `253 - 2 * S ≤ combDepth + bankDepth`!
3. **Pillar 3 (Shift-Coherent Cross-Strip Floor & Anti-Coherence Past `k = 128`):**
   * Exact `M ≤ T * (12 * D + 2)` and `M / (12 * T) ≤ D` floor (`T = 1 → 2^{252} < D`,
     `T = 2^{60} → 2^{190} < D`), automatic non-degeneracy for `B = 2^{256}` carry-bounded
     shared-sheet circuits, AND unconditional arbitrary-branch anti-coherence (`2^{252} < T^2 * D`
     for `T ≤ 2^{125}` at `B = 2^{256}`)!
4. **Pillar 4 (Middle-Waist Diagnosis & Paul's Loophole Test):**
   * Bonus `253 / 256` non-constancy (`1 ≤ D` at `k = 126, 130`) + exact `k = 128` two-sided wall;
   * Exact collapse on anomalous `n = p` (`maxDeg = 1, maxDepth = 1` for EVERY `k`, `0` oracle
     bits, post-isomorphism coordinate) AND smooth `#E = 6` (`maxDeg = 0, maxDepth = 0` on raw
     affine `(x, y)`)! -/
theorem dual_limb_and_cross_strip_master_theorem :
    -- Pillar 1: 251/256 secp256k1 & 379/384 secp384k1 dual-limb bridge
    (((Finset.univ : Finset (Fin 256)).filter fun k => min k.val (256 - k.val) ≤ 125).card = 251 ∧
      (∀ k : Fin 257, k.val ∉ ({126, 127, 128, 129, 130} : Finset ℕ) →
        ∀ H : DualLimbHybridCircuit Secp256k1.p k.val,
          H.side = shorterLimbSide 256 k.val → H.yBits = 0 →
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
              some (m : ZMod Secp256k1.p)) →
          2 ^ (252 - 2 * min k.val (256 - k.val)) < H.maxDeg ∧ 5 ≤ H.maxDeg) ∧
      (∀ E : DualLimbExprCircuit Secp256k1.p 200, E.side = .highQuot → E.yBits = 0 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        141 ≤ E.maxDepth) ∧
      (∀ E : DualLimbExprCircuit Secp256k1.p 250, E.side = .highQuot → E.yBits = 0 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        241 ≤ E.maxDepth) ∧
      (∀ (c : Secp384k1CurveFloor.J0CurveParams)
          (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
          [Fact c.p.Prime] (_hn : Nat.Prime c.n)
          (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0),
          ((Finset.univ : Finset (Fin 384)).filter fun k => min k.val (384 - k.val) ≤ 189).card = 379 ∧
          ∀ k : Fin 385, k.val ∉ ({190, 191, 192, 193, 194} : Finset ℕ) →
            ∀ H : DualLimbHybridCircuit c.p k.val,
              H.side = shorterLimbSide 384 k.val → H.yBits = 0 →
              (∀ m, 1 ≤ m → m < c.n →
                H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m)
                  (j0PtY (b := (c.b : ZMod c.p)) G m) = some (m : ZMod c.p)) →
              2 ^ (380 - 2 * min k.val (384 - k.val)) < H.maxDeg ∧ 5 ≤ H.maxDeg)) ∧
    -- Pillar 2: 4x64-bit CPU limbs + SharedWireStripCircuit past B = 2^128 (B = 2^256, B = 2^512)
    ((∀ H : DualLimbHybridCircuit Secp256k1.p 192, H.side = .highQuot → H.yBits = 0 →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 124 < H.maxDeg) ∧
      (∀ H : TriLimbHybridCircuit Secp256k1.p 32 224,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 124 < H.maxDeg) ∧
      (∀ {B S C : ℕ}, C ≤ 2 ^ 125 → ∀ H : SharedWireStripCircuit Secp256k1.p B S,
        ((Finset.Icc 1 (Secp256k1.n - 1)).image fun m =>
          H.selector (H.strip (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m))).card ≤ C →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 252 < C ^ 2 * H.effectiveMaxDeg) ∧
      (∀ H : SharedWireStripCircuit Secp256k1.p (2 ^ 512) 125,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        5 ≤ H.effectiveMaxDeg ∧ 3 ≤ H.combDepth + H.bankDepth)) ∧
    -- Pillar 3: Carry-bounded / shift-coherent cross-strip floor & anti-coherence at B = 2^256
    ((∀ D : ℕ, Secp256k1.n - 2 ≤ 1 * (12 * D + 2) → 2 ^ 252 < D) ∧
      (∀ D : ℕ, Secp256k1.n - 2 ≤ 2 ^ 60 * (12 * D + 2) → 2 ^ 192 < D ∧ 2 ^ 190 < D) ∧
      (∀ (C : FullBitRoutedRatBank Secp256k1.p (2 ^ 256)) (s T : ℕ),
        T ≤ 2 ^ 125 →
        ((Finset.Icc 1 (Secp256k1.n - 2)).image fun m =>
          (C.route (AlgebraicFloor.ptX m, AlgebraicFloor.ptY m),
           C.route (AlgebraicFloor.ptX (m + s), AlgebraicFloor.ptY (m + s)))).card ≤ T →
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 252 < T ^ 2 * C.maxDeg)) ∧
    -- Pillar 4: Middle-waist 253/256 non-constancy & Paul's Loophole Test (n = p and #E = 6)
    ((((Finset.univ : Finset (Fin 256)).filter fun k => min k.val (256 - k.val) ≤ 126).card = 253) ∧
      (let g5 := WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5;
        WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
        Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
        (∀ (k : ℕ) (side : LimbOracleSide),
          (anomalousDualLimbExprCircuit 5 k side g5).toPolyCircuit.maxDeg = 1 ∧
          (anomalousDualLimbExprCircuit 5 k side g5).maxDepth = 1 ∧
          ∀ (x : ℕ) (y : ZMod 5),
            (anomalousDualLimbExprCircuit 5 k side g5).evalOpt
              (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5)) ∧
        (anomalousSharedWireCircuit 5 g5).effectiveMaxDeg = 1 ∧
        (anomalousSharedWireCircuit 5 g5).bankDepth = 1 ∧
        ∀ (x : ℕ) (y : ZMod 5),
          (anomalousSharedWireCircuit 5 g5).evalOpt
            (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5)) ∧
      (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
        smoothCurve5DualLimbExprCircuit.toPolyCircuit.maxDeg = 0 ∧
        smoothCurve5DualLimbExprCircuit.maxDepth = 0 ∧
        smoothCurve5SharedWireCircuit.effectiveMaxDeg = 0 ∧
        smoothCurve5SharedWireCircuit.bankDepth = 0 ∧
        ∀ m : ℕ, 1 ≤ m → m < 6 →
          ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
            m • WeakCurveEdge.smoothG5 = .some x y hns ∧
            smoothCurve5DualLimbExprCircuit.evalOpt x y = some (m : ZMod 5) ∧
            smoothCurve5SharedWireCircuit.evalOpt x y = some (m : ZMod 5))) := by
  refine ⟨⟨secp256k1_dualLimb_251_of_256_closed.1,
      secp256k1_dualLimb_251_of_256_closed.2.2.2.1,
      secp256k1_dualLimb_high_milestones.2.2.2.1,
      secp256k1_dualLimb_high_milestones.2.2.2.2.2.1,
      fun c hc _ hn G hG_ne hG_ord =>
        ⟨(secp384k1_dualLimb_379_of_384_closed c hc hn G hG_ne hG_ord).1,
         (secp384k1_dualLimb_379_of_384_closed c hc hn G hG_ne hG_ord).2.2.2.1⟩⟩,
    ⟨secp256k1_cpu64_limb_milestones.2.2.1,
      secp256k1_cpu64_limb_milestones.2.2.2.2.1,
      fun hC H hC_card hH => (secp256k1_sharedWireStrip_deg_floor hC H hC_card hH).1,
      secp256k1_sharedWireStrip_milestones.2.2⟩,
    ⟨secp256k1_cross_strip_coherence_milestones.1,
      secp256k1_cross_strip_coherence_milestones.2.1,
      secp256k1_cross_strip_coherence_milestones.2.2.2⟩,
    ⟨secp256k1_middle_waist_diagnosis.1, ?_, ?_⟩⟩
  · rcases dual_limb_paul_loophole_test.1.2 with ⟨hΔ, hcard, hdl, ⟨hsw_deg, hsw_bd, _, hsw_ev⟩⟩
    exact ⟨hΔ, hcard, fun k side => ⟨(hdl k side).2.2.1, (hdl k side).2.2.2.1, (hdl k side).2.2.2.2⟩,
      hsw_deg, hsw_bd, hsw_ev⟩
  · rcases dual_limb_paul_loophole_test.2 with ⟨hcard, hdl_deg, hdl_dep, hsw_deg, hsw_bd, _, hev⟩
    exact ⟨hcard, hdl_deg, hdl_dep, hsw_deg, hsw_bd, hev⟩

end Pillar4WaistLoopholeAndCapstone

end RhoFloor.DualLimbBridgeFloor
