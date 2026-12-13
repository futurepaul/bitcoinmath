module

public import RhoFloor.RationalHalfFloor
public import RhoFloor.RationalBitFloor
public import RhoFloor.GoldreichLevin

/-!
# Unified Algebraic & Division-Circuit Floor for All 256 Key Bits & All `2^256 - 1` Goldreich–Levin Inner Products

Previous single-bit results (`RhoFloor.RationalBitFloor` and `RhoFloor.PTFFloor`) relied on the
negation involution `k ↦ n - k` (`(x, y) ↦ (x, -y)`). However, `Secp256k1.n ≡ 1 (mod 4)` makes
private-key **bit `1`** (`k.testBit 1`) identically **negation-invariant** across every
`1 ≤ k < n` (`secp256k1_bit1_negation_invariant`), and similarly leaves every negation-invariant
Goldreich–Levin mask `r : Fin 256 → Bool` untouched by negation-based obstructions.

This module seals **EVERY SINGLE ONE of the 256 private-key bits `j : Fin 256`** (explicitly
including negation-invariant bit `1`!) **AND EVERY SINGLE ONE of the `2^256 - 1` nonzero
Goldreich–Levin hard-core inner products `⟨encodeNat 256 k, r⟩ mod 2`** (`r ≠ 0`) against
arbitrary rational functions `P / Q`, fan-in-2 arithmetic circuits **with division (`/`) gates**
(`RatArithCircuit`), and pure polynomial circuits with free `+`/`-` gates (`ArithCircuit.mulDepth`),
using a unified **shift-by-`s` linear and squared shift-difference obstruction** in `CurveElem`:

1. **General Linear & Squared Shift-Difference Obstructions (`linShiftObs`, `sqShiftObs`):**
   * For any shift `1 ≤ s < n` and any nonzero constant `c ∈ 𝔽_p`, scaling `P ↦ (s * c⁻¹) * P`
     identifies `linShiftObs P Q s c` (the `(X - x_s)^(3D)`-cleared numerator of
     `(P/Q)(P + s·G) - (P/Q)(P) - c`) directly with `RationalHalfFloor.ratShiftObs`, inheriting
     unconditional non-vanishing (`linShiftObs_ne_zero`) from `rat_shift_obstruction_ne_zero`!
   * For any two distinct field encodings `c₀ ≠ c₁ ∈ 𝔽_p`, the squared shift-difference obstruction
     `sqShiftObs P Q s c₀ c₁ := Δ² - (c₁ - c₀)² · Den²` factors cleanly in `CurveElem` as
     `ceMul (linShiftObs P Q s (c₁ - c₀)) (linShiftObs P Q s (-(c₁ - c₀)))`, yielding immediate
     non-vanishing (`sqShiftObs_ne_zero`) via multiplicativity of `ceNorm`.
   * **Sharp Multiplicity-2 Root Counting (`ce_vanishing_card_le_quot_natDegree`):**
     Whenever both `k` and `n - k` (`ptX k ≠ ptX s`) vanish under `Φ ∈ CurveElem`, both components
     `Φ.1, Φ.2` vanish at `ptX k`, forcing `(X - ptX k)² ∣ ceNorm Φ` and hence root multiplicity
     `≥ 2` in the `(X - x_s)^E`-cancelled quotient `Q_Φ`. Combined with exact order-`3D` vanishing
     at `+s·G`, this attains the exact Riemann–Roch optimum:
     - One-directional flips (`FlipUpSet`): `≤ 6 * max P.totalDegree Q.totalDegree` (outside `{s}`),
       and `≤ 6 * max P.totalDegree Q.totalDegree + 1` overall.
     - Two-directional flips (`FlipSet`): `≤ 12 * max P.totalDegree Q.totalDegree` (outside `{s}`),
       and `≤ 12 * max P.totalDegree Q.totalDegree + 1` overall.

2. **Uniform Disjoint Shift-`2^j` Pairing Across All `j : Fin 256` (`bitShiftPairs_pigeonhole`):**
   * On `[0, 2^256)`, pairing `k` (with `k.testBit j = false`) with `k + 2^j` (zero carry into
     bits `> j`!) partitions all `2^256` integers into `2^255` disjoint pairs differing **only**
     at bit `j`. Restricting to `Icc 1 (n - 1)` leaves at most `(2^256 - n) + 1 < 2^129 + 1`
     unpaired scalars **uniformly for every `j : Fin 256` (`0 ≤ j ≤ 255`)** — and automatically
     excludes the single bad point `k = 2^j` (since `(2^j).testBit j = true`)!
   * For every `j : Fin 256`, every pair `(k, k + 2^j)` flips `keyBit j` upward (`false → true`),
     and for every nonzero mask `r` with `r j = true`, `GoldreichLevin.innerProdMod2_xor_left`
     shows `glBit r (k + 2^j) = !(glBit r k)` on every pair.

3. **Headline Unconditional Floors on Bitcoin's `secp256k1` (Zero `sorry`, Standard Axioms Only):**
   * **ALL 256 Private-Key Bits `j : Fin 256` (including negation-invariant bit `1`!):**
     - `1/2 + 2^-64` correlation (`(n - 1) / 2 + 2 ^ 191 ≤ S.card`):
       **`2 ^ 188 < max P.totalDegree Q.totalDegree`**, **`189 ≤ C.depth`** (`RatArithCircuit`),
       **`189 ≤ C.mulDepth`** (`ArithCircuit`).
     - Exact (`S = Icc 1 (n - 1)`):
       **`2 ^ 252 < max P.totalDegree Q.totalDegree`**, **`253 ≤ C.depth`** (`RatArithCircuit`),
       **`253 ≤ C.mulDepth`** (`ArithCircuit`).
   * **ALL `2^256 - 1` Goldreich–Levin Inner Products `⟨encodeNat 256 k, r⟩ mod 2` (`∃ j, r j = true`):**
     - `1/2 + 2^-64` correlation (`(n - 1) / 2 + 2 ^ 191 ≤ S.card`):
       **`2 ^ 187 < max P.totalDegree Q.totalDegree`**, **`188 ≤ C.depth`** (`RatArithCircuit`),
       **`188 ≤ C.mulDepth`** (`ArithCircuit`).
     - Exact (`S = Icc 1 (n - 1)`):
       **`2 ^ 251 < max P.totalDegree Q.totalDegree`**, **`252 ≤ C.depth`** (`RatArithCircuit`),
       **`252 ≤ C.mulDepth`** (`ArithCircuit`).
-/

@[expose] public section

namespace RhoFloor.InnerProdAlgFloor

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.RationalFloor
open RhoFloor.RationalHalfFloor
open RhoFloor.RationalBitFloor
open RhoFloor.CircuitDefs
open RhoFloor.GoldreichLevin
open scoped Polynomial

/-! ## 1. Boolean Predicates, Two-Value Field Encodings, and Match Predicates -/

/-- Canonical two-value field encoding `false ↦ c₀`, `true ↦ c₁` in `𝔽_p = ZMod p`. -/
def boolEnc (c₀ c₁ : ZMod p) (b : Bool) : ZMod p :=
  if b then c₁ else c₀

/-- The `j`-th binary bit (`0 ≤ j < 256`, little-endian) of a private-key scalar `k : ℕ`. -/
def keyBit (j : Fin 256) (k : ℕ) : Bool :=
  k.testBit j.val

/-- The Goldreich–Levin hard-core inner product `⟨encodeNat 256 k, r⟩ mod 2` for a 256-bit mask
`r : Fin 256 → Bool`. -/
def glBit (r : Fin 256 → Bool) (k : ℕ) : Bool :=
  innerProdMod2 (encodeNat 256 k) r

/-- A rational function `(P, Q)` over `𝔽_p[X, Y]` matches the `boolEnc c₀ c₁`-encoded Boolean
predicate `f` at `secp256k1` scalar `k` without dividing by zero. -/
def RatMatchesPredAt (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p)
    (f : ℕ → Bool) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
  MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = boolEnc c₀ c₁ (f k)

/-- A bivariate polynomial `P ∈ 𝔽_p[X, Y]` matches the `boolEnc c₀ c₁`-encoded Boolean predicate `f`
at `secp256k1` scalar `k`. -/
def PolyMatchesPredAt (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p)
    (f : ℕ → Bool) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] P = boolEnc c₀ c₁ (f k)

/-- Bit `0` under `boolEnc` coincides with `RationalBitFloor.bitEnc`. -/
theorem boolEnc_keyBit_zero (c₀ c₁ : ZMod p) (k : ℕ) :
    boolEnc c₀ c₁ (keyBit ⟨0, by decide⟩ k) = bitEnc c₀ c₁ k := by
  unfold boolEnc keyBit bitEnc
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a standard basis vector `basisVec j`, `glBit (basisVec j)` equals `keyBit j`. -/
theorem glBit_basisVec (j : Fin 256) (k : ℕ) :
    glBit (basisVec j) k = keyBit j k := by
  unfold glBit keyBit
  rw [innerProdMod2_basisVec]
  rfl

/-- Any nonzero 256-bit mask `r ≠ (fun _ => false)` has at least one set coordinate `r j = true`. -/
theorem exists_true_of_ne_zero {r : Fin 256 → Bool} (hr : r ≠ fun _ => false) :
    ∃ j : Fin 256, r j = true := by
  by_contra hno
  push Not at hno
  apply hr
  funext j
  cases hj : r j
  · rfl
  · exact absurd hj (hno j)

/-! ## 2. `CurveElem` Algebra, Chord-Addition Evaluation, Vanishing at `+R`, and Degree Bounds -/

private theorem two_ne_zero_p : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < p := by decide
  omega

private theorem hP_natDegree : hP.natDegree = 3 := by
  unfold hP
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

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

private theorem ceMul_comm (u v : CurveElem) : ceMul u v = ceMul v u := by
  apply Prod.ext <;> dsimp only [ceMul] <;> ring

private theorem ceMul_assoc (u v w : CurveElem) :
    ceMul (ceMul u v) w = ceMul u (ceMul v w) := by
  apply Prod.ext <;> dsimp only [ceMul] <;> ring

private theorem ceMul_add (u v w : CurveElem) :
    ceMul u (ceAdd v w) = ceAdd (ceMul u v) (ceMul u w) := by
  apply Prod.ext <;> dsimp only [ceMul, ceAdd] <;> ring

private theorem ceMul_sub (u v w : CurveElem) :
    ceMul u (ceSub v w) = ceSub (ceMul u v) (ceMul u w) := by
  apply Prod.ext <;> dsimp only [ceMul, ceSub] <;> ring

private theorem ceMul_scale (s : (ZMod p)[X]) (u v : CurveElem) :
    ceMul u (ceScale s v) = ceScale s (ceMul u v) := by
  apply Prod.ext <;> dsimp only [ceMul, ceScale] <;> ring

private theorem cePow_add (u : CurveElem) (a : ℕ) :
    ∀ b : ℕ, cePow u (a + b) = ceMul (cePow u a) (cePow u b)
  | 0 => by
    rw [Nat.add_zero]
    apply Prod.ext <;> dsimp only [cePow, ceMul] <;> ring
  | b + 1 => by
    rw [Nat.add_succ, cePow, cePow, cePow_add u a b, ceMul_assoc]

private theorem ceNorm_mul (u v : CurveElem) : ceNorm (ceMul u v) = ceNorm u * ceNorm v := by
  dsimp only [ceNorm, ceMul]; ring

private theorem ceNorm_pow (u : CurveElem) : ∀ k : ℕ, ceNorm (cePow u k) = ceNorm u ^ k
  | 0 => by dsimp only [cePow, ceNorm]; ring
  | k + 1 => by rw [cePow, ceNorm_mul, ceNorm_pow u k, pow_succ]

/-- Evaluation of a `CurveElem` at a point `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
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
  simp only [ceEval, ceMul, hP, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -(u.2.eval x * v.2.eval x) * hcurve

private theorem ceEval_pow (u : CurveElem) {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + 7) :
    ∀ i : ℕ, ceEval (cePow u i) x y = (ceEval u x y) ^ i
  | 0 => by simp [cePow, ceEval]
  | i + 1 => by rw [cePow, ceEval_mul _ _ hcurve, ceEval_pow u hcurve i, pow_succ]

private theorem ceEval_sumCE (m : ℕ) (g : ℕ → CurveElem) (x y : ZMod p) :
    ceEval (sumCE m g) x y = ∑ i ∈ Finset.range m, ceEval (g i) x y := by
  simp only [sumCE, ceEval, Polynomial.eval_finsetSum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- Exact chord-addition coordinate formula on `secp256k1` over `𝔽_p`: when `ptX k ≠ ptX s`,
`ptX (k + s) = shiftXNum / (ptX k - ptX s)²` and `ptY (k + s) = shiftYNum / (ptX k - ptX s)³`. -/
private theorem secp256k1_add_coords {k s : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hs1 : 1 ≤ s) (hsn : s < n) (hksn : k + s < n)
    (hxne : ptX k ≠ ptX s) :
    ptX (k + s) = ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 2 ∧
    ptY (k + s) = ceEval (shiftYNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 3 := by
  obtain ⟨hns_k, hPk, _, hck⟩ := pt_spec hk1 hkn
  obtain ⟨hns_s, hPs, _, hcs⟩ := pt_spec hs1 hsn
  obtain ⟨hns_ks, hPks, _, _⟩ := pt_spec (k := k + s) (by omega) hksn
  have ha₁ : affCurve.a₁ = 0 := rfl
  have ha₂ : affCurve.a₂ = 0 := rfl
  have ha₃ : affCurve.a₃ = 0 := rfl
  have hdx : ptX k - ptX s ≠ 0 := sub_ne_zero.mpr hxne
  have hsl : affCurve.slope (ptX k) (ptX s) (ptY k) (ptY s) = (ptY k - ptY s) / (ptX k - ptX s) :=
    WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hxNum_val : ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) =
      ptX s * ptX k ^ 2 + ptX s ^ 2 * ptX k + 14 - 2 * ptY s * ptY k := by
    simp only [ceEval, shiftXNum, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hyNum_val : ceEval (shiftYNum (ptX s) (ptY s)) (ptX k) (ptY k) =
      (ptY k - ptY s) * (ptX k * (ptX k - ptX s) ^ 2 -
        ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k)) -
        ptY k * (ptX k - ptX s) ^ 3 := by
    rw [hxNum_val]
    simp only [ceEval, shiftYNum, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination -2 * ptY s * hck + 2 * ptY k * hcs
  have hx' : affCurve.addX (ptX k) (ptX s) (affCurve.slope (ptX k) (ptX s) (ptY k) (ptY s)) =
      ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 2 := by
    rw [hsl, WeierstrassCurve.Affine.addX, ha₁, ha₂, hxNum_val]
    apply mul_right_cancel₀ (pow_ne_zero 2 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    have hsq : ((ptY k - ptY s) / (ptX k - ptX s)) ^ 2 * (ptX k - ptX s) ^ 2 =
        (ptY k - ptY s) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    linear_combination hsq + hck + hcs
  have hy' : affCurve.addY (ptX k) (ptX s) (ptY k)
      (affCurve.slope (ptX k) (ptX s) (ptY k) (ptY s)) =
      ceEval (shiftYNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ha₁, ha₃, hx', hsl, hyNum_val]
    apply mul_right_cancel₀ (pow_ne_zero 3 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdx)]
    have h1 : (ptY k - ptY s) / (ptX k - ptX s) * (ptX k - ptX s) = ptY k - ptY s :=
      div_mul_cancel₀ _ hdx
    have h2 : ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 2 *
        (ptX k - ptX s) ^ 2 = ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hdx)
    have hprod : (ptY k - ptY s) / (ptX k - ptX s) *
        (ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 2 - ptX k) *
        (ptX k - ptX s) ^ 3 =
        (ptY k - ptY s) * (ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) -
          ptX k * (ptX k - ptX s) ^ 2) := by
      calc (ptY k - ptY s) / (ptX k - ptX s) *
            (ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 2 - ptX k) *
            (ptX k - ptX s) ^ 3
          = ((ptY k - ptY s) / (ptX k - ptX s) * (ptX k - ptX s)) *
              ((ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) / (ptX k - ptX s) ^ 2 *
                (ptX k - ptX s) ^ 2) - ptX k * (ptX k - ptX s) ^ 2) := by ring
        _ = (ptY k - ptY s) * (ceEval (shiftXNum (ptX s) (ptY s)) (ptX k) (ptY k) -
              ptX k * (ptX k - ptX s) ^ 2) := by rw [h1, h2]
    linear_combination -hprod
  have hsum_G : (k + s) • G = k • G + s • G := add_nsmul G k s
  rw [hPks, hPk, hPs, WeierstrassCurve.Affine.Point.add_of_X_ne hxne] at hsum_G
  have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsum_G
  exact ⟨hcoords.1.trans hx', hcoords.2.trans hy'⟩

private theorem ceEval_liftShift {xR yR : ZMod p} {E : ℕ} {u : CurveElem}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E)
    {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + 7) (hxne : x ≠ xR) :
    ceEval (liftShift xR yR E u) x y =
      (x - xR) ^ E *
        ceEval u
          (ceEval (shiftXNum xR yR) x y / (x - xR) ^ 2)
          (ceEval (shiftYNum xR yR) x y / (x - xR) ^ 3) := by
  have hdx : x - xR ≠ 0 := sub_ne_zero.mpr hxne
  have hlin : (linR xR).eval x = x - xR := by simp [linR]
  set x' := ceEval (shiftXNum xR yR) x y / (x - xR) ^ 2
  set y' := ceEval (shiftYNum xR yR) x y / (x - xR) ^ 3
  unfold liftShift
  rw [ceEval_add]
  have htA : ceEval (sumCE (u.1.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i)) (cePow (shiftXNum xR yR) i))
      x y = (x - xR) ^ E * u.1.eval x' := by
    rw [ceEval_sumCE, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [ceEval_scale, ceEval_pow _ hcurve, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, hlin]
    simp only [x', div_pow, ← pow_mul]
    have hpow : (x - xR) ^ E = (x - xR) ^ (E - 2 * i) * (x - xR) ^ (2 * i) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have hne : (x - xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
    field_simp [hne]
  have htB : ceEval (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
        (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))) x y =
      (x - xR) ^ E * (y' * u.2.eval x') := by
    by_cases hB0 : u.2 = 0
    · simp [hB0, ceEval]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      rw [ceEval_sumCE, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ceEval_scale, ceEval_mul _ _ hcurve, ceEval_pow _ hcurve,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hlin]
      simp only [x', y', div_pow, ← pow_mul]
      have hpow : (x - xR) ^ E =
          (x - xR) ^ (E - (2 * i + 3)) * ((x - xR) ^ 3 * (x - xR) ^ (2 * i)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      have hne3 : (x - xR) ^ 3 ≠ 0 := pow_ne_zero 3 hdx
      have hne2i : (x - xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
      field_simp [hne3, hne2i]
  rw [htA, htB]
  unfold ceEval
  ring

private theorem linR_natDegree_le (xR : ZMod p) : (linR xR).natDegree ≤ 1 := by
  unfold linR
  exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))

private theorem linR_pow_natDegree_le (xR : ZMod p) (m : ℕ) :
    (linR xR ^ m).natDegree ≤ m :=
  le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left m (linR_natDegree_le xR))

private theorem shiftXNum_deg (xR yR : ZMod p) :
    (shiftXNum xR yR).1.natDegree ≤ 2 ∧ (shiftXNum xR yR).2.natDegree = 0 := by
  dsimp only [shiftXNum]
  refine ⟨?_, Polynomial.natDegree_C _⟩
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans Polynomial.natDegree_mul_le (by simp)
  · exact le_trans Polynomial.natDegree_mul_le (by simp)

private theorem shiftYNum_deg (xR yR : ZMod p) :
    (shiftYNum xR yR).1.natDegree ≤ 3 ∧ (shiftYNum xR yR).2.natDegree ≤ 1 := by
  dsimp only [shiftYNum]
  constructor
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    have := Polynomial.natDegree_mul_le (p := Polynomial.C (3 * xR)) (q := Polynomial.X ^ 2)
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow] at this; omega
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
    have := Polynomial.natDegree_mul_le (p := -Polynomial.C (3 * xR ^ 2)) (q := Polynomial.X)
    simp only [Polynomial.natDegree_neg, Polynomial.natDegree_C, Polynomial.natDegree_X] at this
    omega

private theorem cePow_shiftXNum_deg (xR yR : ZMod p) :
    ∀ i : ℕ,
      (cePow (shiftXNum xR yR) i).1.natDegree ≤ 2 * i ∧
      ((cePow (shiftXNum xR yR) i).2 = 0 ∨ (cePow (shiftXNum xR yR) i).2.natDegree + 2 ≤ 2 * i)
  | 0 => by simp [cePow]
  | i + 1 => by
    rcases cePow_shiftXNum_deg xR yR i with ⟨h1, h2⟩
    rcases shiftXNum_deg xR yR with ⟨hpx, hqx⟩
    dsimp only [cePow, ceMul]
    constructor
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · have := Polynomial.natDegree_mul_le (p := (cePow (shiftXNum xR yR) i).1)
          (q := (shiftXNum xR yR).1)
        omega
      · rcases h2 with h20 | h2d
        · simp [h20]
        · have hm1 := Polynomial.natDegree_mul_le
            (p := hP * (cePow (shiftXNum xR yR) i).2) (q := (shiftXNum xR yR).2)
          have hm2 := Polynomial.natDegree_mul_le (p := hP) (q := (cePow (shiftXNum xR yR) i).2)
          rw [hP_natDegree] at hm2; omega
    · right
      have hd : ((cePow (shiftXNum xR yR) i).1 * (shiftXNum xR yR).2 +
          (cePow (shiftXNum xR yR) i).2 * (shiftXNum xR yR).1).natDegree ≤ 2 * i := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · have := Polynomial.natDegree_mul_le (p := (cePow (shiftXNum xR yR) i).1)
            (q := (shiftXNum xR yR).2)
          omega
        · rcases h2 with h20 | h2d
          · simp [h20]
          · have := Polynomial.natDegree_mul_le (p := (cePow (shiftXNum xR yR) i).2)
              (q := (shiftXNum xR yR).1)
            omega
      omega

private theorem ceMul_shiftYNum_pow_deg (xR yR : ZMod p) (i : ℕ) :
    (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).1.natDegree ≤ 2 * i + 3 ∧
    (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).2.natDegree ≤ 2 * i + 1 := by
  rcases cePow_shiftXNum_deg xR yR i with ⟨h1, h2⟩
  rcases shiftYNum_deg xR yR with ⟨hy1, hy2⟩
  dsimp only [ceMul]
  constructor
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := (shiftYNum xR yR).1)
        (q := (cePow (shiftXNum xR yR) i).1)
      omega
    · rcases h2 with h20 | h2d
      · simp [h20]
      · have hm1 := Polynomial.natDegree_mul_le (p := hP * (shiftYNum xR yR).2)
          (q := (cePow (shiftXNum xR yR) i).2)
        have hm2 := Polynomial.natDegree_mul_le (p := hP) (q := (shiftYNum xR yR).2)
        rw [hP_natDegree] at hm2; omega
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rcases h2 with h20 | h2d
      · simp [h20]
      · have := Polynomial.natDegree_mul_le (p := (shiftYNum xR yR).1)
          (q := (cePow (shiftXNum xR yR) i).2)
        omega
    · have := Polynomial.natDegree_mul_le (p := (shiftYNum xR yR).2)
        (q := (cePow (shiftXNum xR yR) i).1)
      omega

private theorem liftShift_deg {xR yR : ZMod p} {E : ℕ} {u : CurveElem}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E) :
    (liftShift xR yR E u).1.natDegree ≤ E ∧
    ((liftShift xR yR E u).2 = 0 ∨ (liftShift xR yR E u).2.natDegree + 2 ≤ E) := by
  unfold liftShift
  dsimp only [ceAdd]
  have htA1 : (sumCE (u.1.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
        (cePow (shiftXNum xR yR) i)).1.natDegree ≤ E := by
    apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
    dsimp only [ceScale]
    have h1 := (cePow_shiftXNum_deg xR yR i).1
    have hm1 := Polynomial.natDegree_mul_le
      (p := Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
      (q := (cePow (shiftXNum xR yR) i).1)
    have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.1.coeff i))
      (q := linR xR ^ (E - 2 * i))
    have hp := linR_pow_natDegree_le xR (E - 2 * i)
    simp only [Polynomial.natDegree_C] at hm2; omega
  have htA2 : (sumCE (u.1.natDegree + 1) fun i =>
      ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
        (cePow (shiftXNum xR yR) i)).2 = 0 ∨
      (sumCE (u.1.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
          (cePow (shiftXNum xR yR) i)).2.natDegree + 2 ≤ E := by
    by_cases hE2 : E < 2
    · left
      dsimp only [sumCE]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [ceScale, cePow]
    · right
      have hle : (sumCE (u.1.natDegree + 1) fun i =>
          ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
            (cePow (shiftXNum xR yR) i)).2.natDegree ≤ E - 2 := by
        apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [ceScale]
        rcases (cePow_shiftXNum_deg xR yR i).2 with h20 | h2d
        · rw [h20, mul_zero, Polynomial.natDegree_zero]; omega
        · have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
            (q := (cePow (shiftXNum xR yR) i).2)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.1.coeff i))
            (q := linR xR ^ (E - 2 * i))
          have hp := linR_pow_natDegree_le xR (E - 2 * i)
          simp only [Polynomial.natDegree_C] at hm2; omega
      omega
  have htB : (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).1.natDegree ≤ E ∧
      ((if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2 = 0 ∨
      (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
        ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2.natDegree + 2 ≤ E) := by
    by_cases hB0 : u.2 = 0
    · simp [hB0]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      constructor
      · apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [ceScale]
        have h1 := (ceMul_shiftYNum_pow_deg xR yR i).1
        have hm1 := Polynomial.natDegree_mul_le
          (p := Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
          (q := (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).1)
        have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.2.coeff i))
          (q := linR xR ^ (E - (2 * i + 3)))
        have hp := linR_pow_natDegree_le xR (E - (2 * i + 3))
        simp only [Polynomial.natDegree_C] at hm2; omega
      · right
        have hle : (sumCE (u.2.natDegree + 1) fun i =>
            ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
              (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2.natDegree ≤ E - 2 := by
          apply natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
          dsimp only [ceScale]
          have h2 := (ceMul_shiftYNum_pow_deg xR yR i).2
          have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
            (q := (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i)).2)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.2.coeff i))
            (q := linR xR ^ (E - (2 * i + 3)))
          have hp := linR_pow_natDegree_le xR (E - (2 * i + 3))
          simp only [Polynomial.natDegree_C] at hm2; omega
        omega
  constructor
  · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le htA1 htB.1)
  · rcases htA2 with hA0 | hAd <;> rcases htB.2 with hB0 | hBd
    · left; rw [hA0, hB0, add_zero]
    · right; rw [hA0, zero_add]; exact hBd
    · right; rw [hB0, add_zero]; exact hAd
    · right
      have := Polynomial.natDegree_add_le
        (sumCE (u.1.natDegree + 1) fun i =>
          ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
            (cePow (shiftXNum xR yR) i)).2
        (if u.2 = 0 then (0, 0) else sumCE (u.2.natDegree + 1) fun i =>
          ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
            (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))).2
      omega

private theorem ceMul_shift_deg {D : ℕ} {u v : CurveElem}
    (hu1 : u.1.natDegree ≤ 3 * D) (hu2 : u.2 = 0 ∨ u.2.natDegree + 2 ≤ 3 * D)
    (hv1 : 2 * v.1.natDegree ≤ 3 * D) (hv2 : v.2 = 0 ∨ 2 * v.2.natDegree + 3 ≤ 3 * D) :
    2 * (ceMul u v).1.natDegree ≤ 9 * D ∧
    ((ceMul u v).2 = 0 ∨ 2 * (ceMul u v).2.natDegree + 3 ≤ 9 * D) := by
  dsimp only [ceMul]
  constructor
  · have h1 : 2 * (u.1 * v.1).natDegree ≤ 9 * D := by
      have := Polynomial.natDegree_mul_le (p := u.1) (q := v.1); omega
    have h2 : 2 * (hP * u.2 * v.2).natDegree ≤ 9 * D := by
      rcases hu2 with hu0 | hud
      · simp [hu0]
      · rcases hv2 with hv0 | hvd
        · simp [hv0]
        · have hm1 := Polynomial.natDegree_mul_le (p := hP * u.2) (q := v.2)
          have hm2 := Polynomial.natDegree_mul_le (p := hP) (q := u.2)
          rw [hP_natDegree] at hm2; omega
    have := Polynomial.natDegree_add_le (u.1 * v.1) (hP * u.2 * v.2)
    omega
  · rcases hu2 with hu0 | hud <;> rcases hv2 with hv0 | hvd
    · left; simp [hu0, hv0]
    · right
      rw [hu0, zero_mul, add_zero]
      have := Polynomial.natDegree_mul_le (p := u.1) (q := v.2); omega
    · right
      rw [hv0, mul_zero, zero_add]
      have := Polynomial.natDegree_mul_le (p := u.2) (q := v.1); omega
    · right
      have h1 := Polynomial.natDegree_mul_le (p := u.1) (q := v.2)
      have h2 := Polynomial.natDegree_mul_le (p := u.2) (q := v.1)
      have h3 := Polynomial.natDegree_add_le (u.1 * v.2) (u.2 * v.1)
      omega

private def DivByLinPow (xR : ZMod p) (k : ℕ) (u : CurveElem) : Prop :=
  linR xR ^ k ∣ u.1 ∧ linR xR ^ k ∣ u.2

private def VanishesAtR (xR yR : ZMod p) (k : ℕ) (u : CurveElem) : Prop :=
  DivByLinPow xR k (ceMul (cePow (Polynomial.C yR, 1) k) u)

private theorem divByLinPow_add {xR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k u) (hv : DivByLinPow xR k v) : DivByLinPow xR k (ceAdd u v) :=
  ⟨dvd_add hu.1 hv.1, dvd_add hu.2 hv.2⟩

private theorem divByLinPow_sub {xR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k u) (hv : DivByLinPow xR k v) : DivByLinPow xR k (ceSub u v) :=
  ⟨dvd_sub hu.1 hv.1, dvd_sub hu.2 hv.2⟩

private theorem divByLinPow_mul_right {xR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k u) : DivByLinPow xR k (ceMul u v) := by
  refine ⟨dvd_add (dvd_mul_of_dvd_left hu.1 _) ?_,
    dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_left hu.2 _)⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu.2 _) _

private theorem divByLinPow_mul {xR : ZMod p} {k₁ k₂ : ℕ} {u v : CurveElem}
    (hu : DivByLinPow xR k₁ u) (hv : DivByLinPow xR k₂ v) :
    DivByLinPow xR (k₁ + k₂) (ceMul u v) := by
  rw [DivByLinPow, pow_add]
  refine ⟨dvd_add (mul_dvd_mul hu.1 hv.1) ?_,
    dvd_add (mul_dvd_mul hu.1 hv.2) (mul_dvd_mul hu.2 hv.1)⟩
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hu.2 hv.2) hP

private theorem vanishesAtR_zero (xR yR : ZMod p) (u : CurveElem) : VanishesAtR xR yR 0 u := by
  simp [VanishesAtR, DivByLinPow]

private theorem vanishesAtR_add {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k u) (hv : VanishesAtR xR yR k v) :
    VanishesAtR xR yR k (ceAdd u v) := by
  unfold VanishesAtR at hu hv ⊢
  rw [ceMul_add]
  exact divByLinPow_add hu hv

private theorem vanishesAtR_sub {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k u) (hv : VanishesAtR xR yR k v) :
    VanishesAtR xR yR k (ceSub u v) := by
  unfold VanishesAtR at hu hv ⊢
  rw [ceMul_sub]
  exact divByLinPow_sub hu hv

private theorem vanishesAtR_mul_right {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k u) : VanishesAtR xR yR k (ceMul u v) := by
  unfold VanishesAtR at hu ⊢
  rw [← ceMul_assoc]
  exact divByLinPow_mul_right hu

private theorem vanishesAtR_mul_left {xR yR : ZMod p} {k : ℕ} {u v : CurveElem}
    (hv : VanishesAtR xR yR k v) : VanishesAtR xR yR k (ceMul u v) := by
  rw [ceMul_comm]
  exact vanishesAtR_mul_right hv

private theorem vanishesAtR_mul {xR yR : ZMod p} {k₁ k₂ : ℕ} {u v : CurveElem}
    (hu : VanishesAtR xR yR k₁ u) (hv : VanishesAtR xR yR k₂ v) :
    VanishesAtR xR yR (k₁ + k₂) (ceMul u v) := by
  unfold VanishesAtR at hu hv ⊢
  have hre : ceMul (cePow (Polynomial.C yR, 1) (k₁ + k₂)) (ceMul u v) =
      ceMul (ceMul (cePow (Polynomial.C yR, 1) k₁) u)
            (ceMul (cePow (Polynomial.C yR, 1) k₂) v) := by
    rw [cePow_add, ceMul_assoc, ← ceMul_assoc (cePow _ k₂) u v,
      ceMul_comm (cePow _ k₂) u, ceMul_assoc u (cePow _ k₂) v, ← ceMul_assoc]
  rw [hre]
  exact divByLinPow_mul hu hv

private theorem vanishesAtR_scale_linPow {xR yR : ZMod p} {k m : ℕ} (s : (ZMod p)[X])
    {u : CurveElem} (hu : VanishesAtR xR yR k u) :
    VanishesAtR xR yR (m + k) (ceScale (s * linR xR ^ m) u) := by
  unfold VanishesAtR at hu ⊢
  rw [ceMul_scale, cePow_add, ceMul_assoc]
  have hmul : DivByLinPow xR k (ceMul (cePow (Polynomial.C yR, 1) m)
      (ceMul (cePow (Polynomial.C yR, 1) k) u)) := by
    rw [ceMul_comm]
    exact divByLinPow_mul_right hu
  rw [DivByLinPow, pow_add]
  dsimp only [ceScale]
  constructor
  · rcases hmul.1 with ⟨q, hq⟩
    exact ⟨s * q, by rw [hq]; ring⟩
  · rcases hmul.2 with ⟨q, hq⟩
    exact ⟨s * q, by rw [hq]; ring⟩

private theorem vanishesAtR_sumCE {xR yR : ZMod p} {k : ℕ} :
    ∀ (m : ℕ) (g : ℕ → CurveElem),
      (∀ i ∈ Finset.range m, VanishesAtR xR yR k (g i)) →
      VanishesAtR xR yR k (sumCE m g)
  | 0, _, _ => by
    unfold VanishesAtR DivByLinPow sumCE
    simp [ceMul]
  | m + 1, g, hg => by
    have hsplit : sumCE (m + 1) g = ceAdd (sumCE m g) (g m) := by
      apply Prod.ext <;> simp [sumCE, ceAdd, Finset.sum_range_succ]
    rw [hsplit]
    exact vanishesAtR_add
      (vanishesAtR_sumCE m g fun i hi => hg i (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega)))
      (hg m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private theorem vanishesAtR_shiftXNum {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7) :
    VanishesAtR xR yR 2 (shiftXNum xR yR) := by
  have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C (7 : ZMod p) := by
    rw [hcurveR, map_add]
  unfold VanishesAtR DivByLinPow
  dsimp only [cePow, ceMul, shiftXNum, linR, hP]
  constructor
  · refine ⟨Polynomial.C xR * Polynomial.X ^ 3 + Polynomial.C (3 * xR ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (xR ^ 3 - 14) * Polynomial.X - Polynomial.C (14 * xR), ?_⟩
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      (Polynomial.C xR * Polynomial.X ^ 2 + Polynomial.C xR ^ 2 * Polynomial.X -
        4 * Polynomial.X ^ 3 - 14) * hcR
  · refine ⟨-Polynomial.C (2 * yR) * Polynomial.X - Polynomial.C (2 * xR * yR), ?_⟩
    simp only [map_mul, map_neg, map_pow, map_ofNat] at hcR ⊢
    linear_combination -2 * Polynomial.C yR * hcR

private theorem vanishesAtR_shiftYNum {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7) :
    VanishesAtR xR yR 3 (shiftYNum xR yR) := by
  have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C (7 : ZMod p) := by
    rw [hcurveR, map_add]
  unfold VanishesAtR DivByLinPow
  dsimp only [cePow, ceMul, shiftYNum, linR, hP]
  constructor
  · refine ⟨-Polynomial.C (3 * xR ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (7 * xR ^ 3 + 7) * Polynomial.X ^ 3 +
        Polynomial.C (42 * xR - 3 * xR ^ 4) * Polynomial.X ^ 2 +
        Polynomial.C (42 * xR ^ 2) * Polynomial.X -
        Polynomial.C (7 * xR ^ 3 + 196), ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      (Polynomial.C yR ^ 2 * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28) +
        (Polynomial.C xR ^ 3 + 7) * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28) +
        3 * (Polynomial.X ^ 3 + 7) * (-3 * Polynomial.C xR ^ 2 * Polynomial.X - Polynomial.C xR ^ 3 - 28) +
        3 * (Polynomial.X ^ 3 + 7) * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28)) * hcR
  · refine ⟨Polynomial.C yR * Polynomial.X ^ 3 + Polynomial.C (6 * xR * yR) * Polynomial.X ^ 2 +
        Polynomial.C (6 * xR ^ 2 * yR) * Polynomial.X + Polynomial.C ((xR ^ 3 - 28) * yR), ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      Polynomial.C yR * (3 * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 28) +
        (-3 * Polynomial.C xR ^ 2 * Polynomial.X - Polynomial.C xR ^ 3 - 28)) * hcR

private theorem vanishesAtR_cePow_shiftXNum {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7) :
    ∀ i : ℕ, VanishesAtR xR yR (2 * i) (cePow (shiftXNum xR yR) i)
  | 0 => vanishesAtR_zero xR yR _
  | i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, cePow]
    exact vanishesAtR_mul (vanishesAtR_cePow_shiftXNum hcurveR i) (vanishesAtR_shiftXNum hcurveR)

private theorem vanishesAtR_liftShift {xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + 7)
    {E : ℕ} {u : CurveElem}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E) :
    VanishesAtR xR yR E (liftShift xR yR E u) := by
  unfold liftShift
  refine vanishesAtR_add ?_ ?_
  · apply vanishesAtR_sumCE
    intro i hi
    rw [Finset.mem_range] at hi
    have hEq : E - 2 * i + 2 * i = E := Nat.sub_add_cancel (by omega)
    have hvan := vanishesAtR_scale_linPow (Polynomial.C (u.1.coeff i))
      (m := E - 2 * i) (vanishesAtR_cePow_shiftXNum hcurveR i)
    rwa [hEq] at hvan
  · by_cases hB0 : u.2 = 0
    · simp only [hB0, ↓reduceIte]
      unfold VanishesAtR DivByLinPow; simp [ceMul]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      apply vanishesAtR_sumCE
      intro i hi
      rw [Finset.mem_range] at hi
      have hEq : E - (2 * i + 3) + (3 + 2 * i) = E := by omega
      have hvan := vanishesAtR_scale_linPow (Polynomial.C (u.2.coeff i))
        (m := E - (2 * i + 3))
        (vanishesAtR_mul (vanishesAtR_shiftYNum hcurveR) (vanishesAtR_cePow_shiftXNum hcurveR i))
      rwa [hEq] at hvan

private theorem secp256k1_x_ne_zero {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + 7) : x ≠ 0 := by
  intro hx0
  rw [hx0, zero_pow (by decide), zero_add] at hcurve
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hsq7 : IsSquare ((7 : ℕ) : ZMod p) :=
    ⟨y, by simpa only [Nat.cast_ofNat, sq] using hcurve.symm⟩
  have hnot := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 7)
    (by decide) (by decide) (by decide)).mp hsq7
  apply hnot
  have hp7 : (p : ZMod 7) = 1 := by
    rw [← ZMod.natCast_mod p 7]
    have : p % 7 = 1 := by decide
    rw [this]; rfl
  rw [hp7]
  exact ⟨1, by ring⟩

private theorem linR_pow_dvd_ceNorm_of_vanishesAtR {xR yR : ZMod p}
    (hcurveR : yR ^ 2 = xR ^ 3 + 7) {E : ℕ} {u : CurveElem}
    (hvan : VanishesAtR xR yR E u) :
    linR xR ^ E ∣ ceNorm u := by
  have hxR_ne : xR ≠ 0 := secp256k1_x_ne_zero hcurveR
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 3 < p := by decide
    omega
  have h3x2_ne : (3 * xR ^ 2 : ZMod p) ≠ 0 := mul_ne_zero h3_ne (pow_ne_zero 2 hxR_ne)
  have hdvd2E : linR xR ^ (2 * E) ∣ ceNorm (ceMul (cePow (Polynomial.C yR, 1) E) u) := by
    unfold VanishesAtR DivByLinPow at hvan
    rcases hvan.1 with ⟨q₁, hq₁⟩
    rcases hvan.2 with ⟨q₂, hq₂⟩
    refine ⟨q₁ ^ 2 - hP * q₂ ^ 2, ?_⟩
    dsimp only [ceNorm]
    rw [hq₁, hq₂, two_mul, pow_add]
    ring
  rw [ceNorm_mul, ceNorm_pow] at hdvd2E
  set qR : (ZMod p)[X] := Polynomial.X ^ 2 + Polynomial.C xR * Polynomial.X + Polynomial.C (xR ^ 2)
  have hnorm_psi : ceNorm (Polynomial.C yR, 1) = -(linR xR * qR) := by
    dsimp only [ceNorm, linR, qR, hP]
    have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C (7 : ZMod p) := by
      rw [hcurveR, map_add]
    simp only [map_pow, map_ofNat] at hcR ⊢
    linear_combination hcR
  rw [hnorm_psi, neg_pow, mul_pow] at hdvd2E
  have hlin_ne : linR xR ≠ 0 := Polynomial.X_sub_C_ne_zero xR
  have hdvdE_sign : linR xR ^ E ∣ (-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u := by
    have hre : (-1 : (ZMod p)[X]) ^ E * (linR xR ^ E * qR ^ E) * ceNorm u =
        linR xR ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u) := by ring
    rw [two_mul, pow_add, hre] at hdvd2E
    exact (mul_dvd_mul_iff_left (pow_ne_zero E hlin_ne)).mp hdvd2E
  have hdvdE_q : linR xR ^ E ∣ qR ^ E * ceNorm u := by
    have hmul := dvd_mul_of_dvd_right hdvdE_sign ((-1 : (ZMod p)[X]) ^ E)
    have hcancel : (-1 : (ZMod p)[X]) ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u) =
        qR ^ E * ceNorm u := by
      calc (-1 : (ZMod p)[X]) ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * ceNorm u)
          = ((-1 : (ZMod p)[X]) * (-1)) ^ E * (qR ^ E * ceNorm u) := by rw [mul_pow]; ring
        _ = qR ^ E * ceNorm u := by norm_num
    rwa [hcancel] at hmul
  have hcop : IsCoprime (linR xR) qR := by
    set c : ZMod p := (3 * xR ^ 2)⁻¹
    refine ⟨-Polynomial.C c * (Polynomial.X + Polynomial.C (2 * xR)), Polynomial.C c, ?_⟩
    have hc_mul : c * (3 * xR ^ 2) = 1 := inv_mul_cancel₀ h3x2_ne
    have hc_poly : Polynomial.C c * Polynomial.C (3 * xR ^ 2) = (1 : (ZMod p)[X]) := by
      rw [← map_mul, hc_mul, map_one]
    dsimp only [linR, qR]
    simp only [map_mul, map_pow, map_ofNat] at hc_poly ⊢
    linear_combination hc_poly
  exact (hcop.pow (m := E) (n := E)).dvd_of_dvd_mul_left hdvdE_q

/-! ## 3. General Linear & Squared Shift-Difference Obstructions (`linShiftObs`, `sqShiftObs`) -/

/-- General linear rational shift-difference obstruction `linShiftObs P Q s c ∈ CurveElem`:
the `(X - x_s)^(3D)`-cleared numerator of `(P/Q)(P + s·G) - (P/Q)(P) - c` for ANY shift `s` and
ANY constant `c ∈ 𝔽_p`. -/
noncomputable def linShiftObs (P Q : MvPolynomial (Fin 2) (ZMod p)) (s : ℕ) (c : ZMod p) :
    CurveElem :=
  let D := max P.totalDegree Q.totalDegree
  let uP : CurveElem := (reduceA P, reduceB P)
  let uQ : CurveElem := (reduceA Q, reduceB Q)
  let P_shift := liftShift (ptX s) (ptY s) (3 * D) uP
  let Q_shift := liftShift (ptX s) (ptY s) (3 * D) uQ
  ceSub (ceMul P_shift uQ)
    (ceMul (ceAdd uP (ceScale (Polynomial.C c) uQ)) Q_shift)

/-- General squared rational shift-difference obstruction `sqShiftObs P Q s c₀ c₁ ∈ CurveElem`:
the `(X - x_s)^(6D)`-cleared numerator of `((P/Q)(P + s·G) - (P/Q)(P))² - (c₁ - c₀)²`. -/
noncomputable def sqShiftObs (P Q : MvPolynomial (Fin 2) (ZMod p)) (s : ℕ) (c₀ c₁ : ZMod p) :
    CurveElem :=
  let D := max P.totalDegree Q.totalDegree
  let uP : CurveElem := (reduceA P, reduceB P)
  let uQ : CurveElem := (reduceA Q, reduceB Q)
  let P_shift := liftShift (ptX s) (ptY s) (3 * D) uP
  let Q_shift := liftShift (ptX s) (ptY s) (3 * D) uQ
  let Δ := ceSub (ceMul P_shift uQ) (ceMul uP Q_shift)
  let Den := ceMul uQ Q_shift
  ceSub (ceMul Δ Δ) (ceScale (Polynomial.C ((c₁ - c₀) ^ 2)) (ceMul Den Den))

/-- Exact difference-of-squares factorization in `CurveElem`:
`sqShiftObs P Q s c₀ c₁ = linShiftObs P Q s (c₁ - c₀) * linShiftObs P Q s (-(c₁ - c₀))`. -/
theorem sqShiftObs_eq_mul_linShiftObs (P Q : MvPolynomial (Fin 2) (ZMod p)) (s : ℕ)
    (c₀ c₁ : ZMod p) :
    sqShiftObs P Q s c₀ c₁ =
      ceMul (linShiftObs P Q s (c₁ - c₀)) (linShiftObs P Q s (-(c₁ - c₀))) := by
  unfold sqShiftObs linShiftObs
  dsimp only
  apply Prod.ext <;>
    simp only [ceMul, ceSub, ceAdd, ceScale, map_pow, map_neg, map_sub] <;>
    ring

/-! ### Scaling Reduction of `linShiftObs` to `RationalHalfFloor.ratShiftObs` -/

private theorem support_C_mul {α : ZMod p} (hα : α ≠ 0) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (MvPolynomial.C α * P).support = P.support := by
  ext m
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, mul_ne_zero_iff]
  exact and_iff_right hα

private theorem totalDegree_C_mul {α : ZMod p} (hα : α ≠ 0) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (MvPolynomial.C α * P).totalDegree = P.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [support_C_mul hα P]

private theorem reduceA_C_mul {α : ZMod p} (hα : α ≠ 0) (P : MvPolynomial (Fin 2) (ZMod p)) :
    reduceA (MvPolynomial.C α * P) = Polynomial.C α * reduceA P := by
  unfold reduceA
  rw [support_C_mul hα P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_C_mul, map_mul]
  split_ifs <;> ring

private theorem reduceB_C_mul {α : ZMod p} (hα : α ≠ 0) (P : MvPolynomial (Fin 2) (ZMod p)) :
    reduceB (MvPolynomial.C α * P) = Polynomial.C α * reduceB P := by
  unfold reduceB
  rw [support_C_mul hα P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_C_mul, map_mul]
  split_ifs <;> ring

private theorem liftShift_scale_C {xR yR α : ZMod p} (hα : α ≠ 0) (E : ℕ) (u : CurveElem) :
    liftShift xR yR E (ceScale (Polynomial.C α) u) =
      ceScale (Polynomial.C α) (liftShift xR yR E u) := by
  have hCα : (Polynomial.C α : (ZMod p)[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hα
  have hd1 : (Polynomial.C α * u.1).natDegree = u.1.natDegree := Polynomial.natDegree_C_mul hα
  have hd2 : (Polynomial.C α * u.2).natDegree = u.2.natDegree := Polynomial.natDegree_C_mul hα
  have hiff : Polynomial.C α * u.2 = 0 ↔ u.2 = 0 := by simp [hCα]
  have hsumA :
      (sumCE ((Polynomial.C α * u.1).natDegree + 1) fun i =>
        ceScale (Polynomial.C ((Polynomial.C α * u.1).coeff i) * linR xR ^ (E - 2 * i))
          (cePow (shiftXNum xR yR) i)) =
      ceScale (Polynomial.C α)
        (sumCE (u.1.natDegree + 1) fun i =>
          ceScale (Polynomial.C (u.1.coeff i) * linR xR ^ (E - 2 * i))
            (cePow (shiftXNum xR yR) i)) := by
    rw [hd1]
    apply Prod.ext <;>
    · dsimp only [sumCE, ceScale]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_C_mul, map_mul]
      ring
  have hsumB :
      (if Polynomial.C α * u.2 = 0 then (0, 0)
        else sumCE ((Polynomial.C α * u.2).natDegree + 1) fun i =>
          ceScale (Polynomial.C ((Polynomial.C α * u.2).coeff i) * linR xR ^ (E - (2 * i + 3)))
            (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))) =
      ceScale (Polynomial.C α)
        (if u.2 = 0 then (0, 0)
          else sumCE (u.2.natDegree + 1) fun i =>
            ceScale (Polynomial.C (u.2.coeff i) * linR xR ^ (E - (2 * i + 3)))
              (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))) := by
    rw [hd2]
    by_cases h2 : u.2 = 0
    · simp [h2, ceScale]
    · have h2' : Polynomial.C α * u.2 ≠ 0 := fun h => h2 (hiff.mp h)
      simp only [h2, h2', ↓reduceIte]
      apply Prod.ext <;>
      · dsimp only [sumCE, ceScale]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.coeff_C_mul, map_mul]
        ring
  have hstep :
      liftShift xR yR E (ceScale (Polynomial.C α) u) =
        ceAdd
          (sumCE ((Polynomial.C α * u.1).natDegree + 1) fun i =>
            ceScale (Polynomial.C ((Polynomial.C α * u.1).coeff i) * linR xR ^ (E - 2 * i))
              (cePow (shiftXNum xR yR) i))
          (if Polynomial.C α * u.2 = 0 then (0, 0)
            else sumCE ((Polynomial.C α * u.2).natDegree + 1) fun i =>
              ceScale (Polynomial.C ((Polynomial.C α * u.2).coeff i) * linR xR ^ (E - (2 * i + 3)))
                (ceMul (shiftYNum xR yR) (cePow (shiftXNum xR yR) i))) := rfl
  rw [hstep, hsumA, hsumB]
  unfold liftShift
  apply Prod.ext <;> dsimp only [ceAdd, ceScale] <;> ring

/-- **General Linear Shift-Obstruction Non-Vanishing (`linShiftObs_ne_zero`):**
For ANY `P, Q ∈ 𝔽_p[X, Y]` with `Q` not identically zero on `y² = x³ + 7`, ANY shift `1 ≤ s < n`,
and ANY nonzero constant `c ∈ 𝔽_p`, `linShiftObs P Q s c ≠ (0, 0)`.

Proved cleanly in 10 lines by scaling `P ↦ (s * c⁻¹) * P` and invoking
`RationalHalfFloor.rat_shift_obstruction_ne_zero` directly! -/
theorem linShiftObs_ne_zero (P Q : MvPolynomial (Fin 2) (ZMod p)) {s : ℕ} {c : ZMod p}
    (hs1 : 1 ≤ s) (hsn : s < n) (hc : c ≠ 0)
    (hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0) :
    (linShiftObs P Q s c).1 ≠ 0 ∨ (linShiftObs P Q s c).2 ≠ 0 := by
  have hs_ne : (s : ZMod p) ≠ 0 := by
    intro hs0
    have hdvd : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp hs0
    have hle : p ≤ s := Nat.le_of_dvd (by omega) hdvd
    have hlt : n < p := by decide
    omega
  set α : ZMod p := (s : ZMod p) * c⁻¹
  have hα_ne : α ≠ 0 := mul_ne_zero hs_ne (inv_ne_zero hc)
  have hαc : α * c = (s : ZMod p) := by
    dsimp only [α]
    rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
  have hscale :
      ratShiftObs (MvPolynomial.C α * P) Q s =
        ceScale (Polynomial.C α) (linShiftObs P Q s c) := by
    unfold ratShiftObs linShiftObs
    rw [totalDegree_C_mul hα_ne P, reduceA_C_mul hα_ne P, reduceB_C_mul hα_ne P]
    dsimp only
    have hPair : (Polynomial.C α * reduceA P, Polynomial.C α * reduceB P) =
        ceScale (Polynomial.C α) (reduceA P, reduceB P) := rfl
    rw [hPair, liftShift_scale_C hα_ne]
    have hCs : (Polynomial.C (s : ZMod p) : (ZMod p)[X]) = Polynomial.C α * Polynomial.C c := by
      rw [← map_mul, hαc]
    rw [hCs]
    apply Prod.ext <;> dsimp only [ceSub, ceMul, ceAdd, ceScale] <;> ring
  have hrat_ne := rat_shift_obstruction_ne_zero (MvPolynomial.C α * P) Q hs1 hsn hQ_ne
  rw [hscale] at hrat_ne
  rcases hrat_ne with h1 | h2
  · left; exact right_ne_zero_of_mul h1
  · right; exact right_ne_zero_of_mul h2

/-- **Squared Shift-Difference Obstruction Non-Vanishing (`sqShiftObs_ne_zero`):**
For ANY `P, Q ∈ 𝔽_p[X, Y]` with `Q` not identically zero on `y² = x³ + 7`, ANY shift `1 ≤ s < n`,
and ANY two distinct field encodings `c₀ ≠ c₁ ∈ 𝔽_p`, `sqShiftObs P Q s c₀ c₁ ≠ (0, 0)`. -/
theorem sqShiftObs_ne_zero (P Q : MvPolynomial (Fin 2) (ZMod p)) {s : ℕ} {c₀ c₁ : ZMod p}
    (hs1 : 1 ≤ s) (hsn : s < n) (hc : c₀ ≠ c₁)
    (hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0) :
    (sqShiftObs P Q s c₀ c₁).1 ≠ 0 ∨ (sqShiftObs P Q s c₀ c₁).2 ≠ 0 := by
  have hc_pos : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr hc.symm
  have hc_neg : -(c₁ - c₀) ≠ 0 := neg_ne_zero.mpr hc_pos
  have hN1 : ceNorm (linShiftObs P Q s (c₁ - c₀)) ≠ 0 :=
    curve_norm_ne_zero (linShiftObs_ne_zero P Q hs1 hsn hc_pos hQ_ne)
  have hN2 : ceNorm (linShiftObs P Q s (-(c₁ - c₀))) ≠ 0 :=
    curve_norm_ne_zero (linShiftObs_ne_zero P Q hs1 hsn hc_neg hQ_ne)
  have hNsq : ceNorm (sqShiftObs P Q s c₀ c₁) ≠ 0 := by
    rw [sqShiftObs_eq_mul_linShiftObs, ceNorm_mul]
    exact mul_ne_zero hN1 hN2
  by_contra hboth
  push Not at hboth
  apply hNsq
  simp [ceNorm, hboth.1, hboth.2]

/-! ### Exact Quotient Norm Factorization & Multiplicity-2 Root Counting -/

/-- For any `1 ≤ s < n` and `c ≠ 0`, `ceNorm (linShiftObs P Q s c)` factors as
`(X - ptX s)^(3D) * Q_Φ` with `Q_Φ ≠ 0` and `Q_Φ.natDegree ≤ 6 * max P.totalDegree Q.totalDegree`. -/
private theorem linShiftObs_norm_factor (P Q : MvPolynomial (Fin 2) (ZMod p)) {s : ℕ} {c : ZMod p}
    (hs1 : 1 ≤ s) (hsn : s < n) (hc : c ≠ 0)
    (hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0) :
    ∃ Q_Φ : (ZMod p)[X],
      ceNorm (linShiftObs P Q s c) = linR (ptX s) ^ (3 * max P.totalDegree Q.totalDegree) * Q_Φ ∧
      Q_Φ ≠ 0 ∧ Q_Φ.natDegree ≤ 6 * max P.totalDegree Q.totalDegree := by
  set D := max P.totalDegree Q.totalDegree
  set uP : CurveElem := (reduceA P, reduceB P)
  set uQ : CurveElem := (reduceA Q, reduceB Q)
  set Φ : CurveElem := linShiftObs P Q s c
  obtain ⟨_, _, _, hcR⟩ := pt_spec hs1 hsn
  have hPD : P.totalDegree ≤ D := le_max_left _ _
  have hQD : Q.totalDegree ≤ D := le_max_right _ _
  have hPA : 2 * uP.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le P) (by omega)
  have hPB : uP.2 ≠ 0 → 2 * uP.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le P h) (by omega)
  have hQA : 2 * uQ.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le Q) (by omega)
  have hQB : uQ.2 ≠ 0 → 2 * uQ.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le Q h) (by omega)
  have hNorm_ne : ceNorm Φ ≠ 0 :=
    curve_norm_ne_zero (linShiftObs_ne_zero P Q hs1 hsn hc hQ_ne)
  have hPR_deg : 2 * (ceAdd uP (ceScale (Polynomial.C c) uQ)).1.natDegree ≤ 3 * D ∧
      ((ceAdd uP (ceScale (Polynomial.C c) uQ)).2 = 0 ∨
        2 * (ceAdd uP (ceScale (Polynomial.C c) uQ)).2.natDegree + 3 ≤ 3 * D) := by
    dsimp only [ceAdd, ceScale]
    constructor
    · have h1 := Polynomial.natDegree_add_le uP.1 (Polynomial.C c * uQ.1)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C c) (q := uQ.1)
      simp only [Polynomial.natDegree_C] at h2; omega
    · by_cases hPB0 : uP.2 = 0 <;> by_cases hQB0 : uQ.2 = 0
      · left; simp [hPB0, hQB0]
      · right
        have hQB' := hQB hQB0
        rw [hPB0, zero_add]
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C c) (q := uQ.2)
        simp only [Polynomial.natDegree_C] at h2; omega
      · right
        have hPB' := hPB hPB0
        rw [hQB0, mul_zero, add_zero]; omega
      · right
        have hPB' := hPB hPB0
        have hQB' := hQB hQB0
        have h1 := Polynomial.natDegree_add_le uP.2 (Polynomial.C c * uQ.2)
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C c) (q := uQ.2)
        simp only [Polynomial.natDegree_C] at h2; omega
  have hPshift_deg := liftShift_deg (xR := ptX s) (yR := ptY s) hPA hPB
  have hQshift_deg := liftShift_deg (xR := ptX s) (yR := ptY s) hQA hQB
  have hT1_deg := ceMul_shift_deg hPshift_deg.1 hPshift_deg.2 hQA
    (by
      by_cases h : uQ.2 = 0
      · exact Or.inl h
      · exact Or.inr (hQB h))
  have hT2_deg := ceMul_shift_deg hQshift_deg.1 hQshift_deg.2 hPR_deg.1 hPR_deg.2
  have hPhi_deg : 2 * Φ.1.natDegree ≤ 9 * D ∧ (Φ.2 = 0 ∨ 2 * Φ.2.natDegree + 3 ≤ 9 * D) := by
    have hPhi_def : Φ = ceSub
        (ceMul (liftShift (ptX s) (ptY s) (3 * D) uP) uQ)
        (ceMul (liftShift (ptX s) (ptY s) (3 * D) uQ)
          (ceAdd uP (ceScale (Polynomial.C c) uQ))) := by
      dsimp only [Φ, linShiftObs]
      rw [ceMul_comm (ceAdd uP (ceScale (Polynomial.C c) uQ))]
    rw [hPhi_def]
    dsimp only [ceSub]
    constructor
    · have := Polynomial.natDegree_sub_le
        (ceMul (liftShift (ptX s) (ptY s) (3 * D) uP) uQ).1
        (ceMul (liftShift (ptX s) (ptY s) (3 * D) uQ)
          (ceAdd uP (ceScale (Polynomial.C c) uQ))).1
      omega
    · rcases hT1_deg.2 with h10 | h1d <;> rcases hT2_deg.2 with h20 | h2d
      · left; rw [h10, h20, sub_zero]
      · right; rw [h10, zero_sub, Polynomial.natDegree_neg]; exact h2d
      · right; rw [h20, sub_zero]; exact h1d
      · right
        have := Polynomial.natDegree_sub_le
          (ceMul (liftShift (ptX s) (ptY s) (3 * D) uP) uQ).2
          (ceMul (liftShift (ptX s) (ptY s) (3 * D) uQ)
            (ceAdd uP (ceScale (Polynomial.C c) uQ))).2
        omega
  have hNorm_deg : (ceNorm Φ).natDegree ≤ 9 * D := by
    dsimp only [ceNorm]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_pow_le (p := Φ.1) (n := 2); omega
    · rcases hPhi_deg.2 with h20 | h2d
      · simp [h20]
      · have h1 := Polynomial.natDegree_mul_le (p := hP) (q := Φ.2 ^ 2)
        have h2 := Polynomial.natDegree_pow_le (p := Φ.2) (n := 2)
        rw [hP_natDegree] at h1; omega
  have hPhi_van : VanishesAtR (ptX s) (ptY s) (3 * D) Φ := by
    dsimp only [Φ, linShiftObs]
    exact vanishesAtR_sub
      (vanishesAtR_mul_right (vanishesAtR_liftShift hcR hPA hPB))
      (vanishesAtR_mul_left (vanishesAtR_liftShift hcR hQA hQB))
  obtain ⟨Q_Φ, hQ_Φ_eq⟩ := linR_pow_dvd_ceNorm_of_vanishesAtR hcR hPhi_van
  have hQ_Φ_ne : Q_Φ ≠ 0 := fun h0 => hNorm_ne (by rw [hQ_Φ_eq, h0, mul_zero])
  have hlin_monic : (linR (ptX s)).Monic := Polynomial.monic_X_sub_C (ptX s)
  have hlin_deg1 : (linR (ptX s)).natDegree = 1 := Polynomial.natDegree_X_sub_C (ptX s)
  have hlinPow_deg : (linR (ptX s) ^ (3 * D)).natDegree = 3 * D := by
    rw [Polynomial.natDegree_pow, hlin_deg1, mul_one]
  have hQ_Φ_deg : Q_Φ.natDegree ≤ 6 * D := by
    have hmul_deg := congrArg Polynomial.natDegree hQ_Φ_eq
    rw [Polynomial.natDegree_mul (hlin_monic.pow (3 * D)).ne_zero hQ_Φ_ne, hlinPow_deg] at hmul_deg
    omega
  exact ⟨Q_Φ, hQ_Φ_eq, hQ_Φ_ne, hQ_Φ_deg⟩

/-- Companion factorization for `sqShiftObs`: `ceNorm (sqShiftObs P Q s c₀ c₁)` factors as
`(X - ptX s)^(6D) * Q_sq` with `Q_sq ≠ 0` and `Q_sq.natDegree ≤ 12 * max P.totalDegree Q.totalDegree`. -/
private theorem sqShiftObs_norm_factor (P Q : MvPolynomial (Fin 2) (ZMod p)) {s : ℕ}
    {c₀ c₁ : ZMod p} (hs1 : 1 ≤ s) (hsn : s < n) (hc : c₀ ≠ c₁)
    (hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0) :
    ∃ Q_sq : (ZMod p)[X],
      ceNorm (sqShiftObs P Q s c₀ c₁) =
        linR (ptX s) ^ (6 * max P.totalDegree Q.totalDegree) * Q_sq ∧
      Q_sq ≠ 0 ∧ Q_sq.natDegree ≤ 12 * max P.totalDegree Q.totalDegree := by
  have hc_pos : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr hc.symm
  have hc_neg : -(c₁ - c₀) ≠ 0 := neg_ne_zero.mpr hc_pos
  obtain ⟨Q₁, hQ₁_eq, hQ₁_ne, hQ₁_deg⟩ := linShiftObs_norm_factor P Q hs1 hsn hc_pos hQ_ne
  obtain ⟨Q₂, hQ₂_eq, hQ₂_ne, hQ₂_deg⟩ := linShiftObs_norm_factor P Q hs1 hsn hc_neg hQ_ne
  refine ⟨Q₁ * Q₂, ?_, mul_ne_zero hQ₁_ne hQ₂_ne, ?_⟩
  · rw [sqShiftObs_eq_mul_linShiftObs, ceNorm_mul, hQ₁_eq, hQ₂_eq]
    have h6 : 6 * max P.totalDegree Q.totalDegree =
        3 * max P.totalDegree Q.totalDegree + 3 * max P.totalDegree Q.totalDegree := by omega
    rw [h6, pow_add]
    ring
  · have := Polynomial.natDegree_mul_le (p := Q₁) (q := Q₂)
    omega

private theorem sum_count_le_card {α : Type*} [DecidableEq α] (Z : Finset α) (m : Multiset α) :
    ∑ z ∈ Z, m.count z ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons]
    have hstep : ∑ z ∈ Z, (a ::ₘ s).count z =
        (∑ z ∈ Z, s.count z) + (if a ∈ Z then 1 else 0) := by
      have hterm : ∀ z ∈ Z, (a ::ₘ s).count z = s.count z + (if z = a then 1 else 0) :=
        fun z _ => by rw [Multiset.count_cons]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [hstep]
    split_ifs <;> omega

/-- On `secp256k1`, two scalars `k, k₀ ∈ Icc 1 (n - 1)` with `ptX k = ptX k₀` satisfy
`k = k₀ ∨ k = n - k₀`. -/
private theorem eq_or_eq_sub_of_ptX_eq {k k₀ : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ < n) (hX : ptX k = ptX k₀) :
    k = k₀ ∨ k = n - k₀ := by
  obtain ⟨hns_k, hPk, _, _⟩ := pt_spec hk1 hkn
  obtain ⟨hns_0, hP0, _, _⟩ := pt_spec hk₀1 hk₀n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_0)).mp hX
  rw [← hPk, ← hP0] at hiff
  rcases hiff with heq | hneg
  · left
    have hsub : (k : ZMod n) • gen = (k₀ : ZMod n) • gen := by
      ext
      rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt hk₀n]
      exact heq
    have hz := congrArg ZMod.val (smul_gen_bijective.1 hsub)
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hkn, Nat.mod_eq_of_lt hk₀n] at hz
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

/-- **Sharp Multiplicity-2 Curve-Element Root-Counting Bound:**
If `ceNorm Φ = linR (ptX s) ^ E * Q_Φ` with `Q_Φ ≠ 0`, and `Φ` vanishes at `(ptX k, ptY k)` for
every `k ∈ A ⊆ Icc 1 (n - 1)` with `ptX k ≠ ptX s`, then **`A.card ≤ Q_Φ.natDegree`** (with NO
factor-of-2 loss from `±y` pairs: whenever both `k` and `n - k` lie in `A`, both `Φ.1` and `Φ.2`
vanish at `ptX k`, contributing root multiplicity `≥ 2` to `Q_Φ`!). -/
private theorem ce_vanishing_card_le_quot_natDegree (Φ : CurveElem) (xR : ZMod p) (E : ℕ)
    (Q_Φ : (ZMod p)[X]) (hfac : ceNorm Φ = linR xR ^ E * Q_Φ) (hQ_ne : Q_Φ ≠ 0)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 (n - 1))
    (hA_ne : ∀ k ∈ A, ptX k ≠ xR)
    (hA_zero : ∀ k ∈ A, ceEval Φ (ptX k) (ptY k) = 0) :
    A.card ≤ Q_Φ.natDegree := by
  classical
  let Z : Finset (ZMod p) := A.image ptX
  have hpart : A.card = ∑ z ∈ Z, (A.filter fun k => ptX k = z).card := by
    have hbi : A = Z.biUnion fun z => A.filter fun k => ptX k = z := by
      ext k
      simp only [Z, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hk => ⟨ptX k, ⟨k, hk, rfl⟩, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro z₁ _ z₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hfib_le : ∀ z ∈ Z, (A.filter fun k => ptX k = z).card ≤ Q_Φ.roots.count z := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨k₀, hk₀A, rfl⟩
    have hk₀_i := Finset.mem_Icc.mp (hA_sub hk₀A)
    have hk₀n : k₀ < n := by omega
    obtain ⟨_, _, hy₀, hck₀⟩ := pt_spec hk₀_i.1 hk₀n
    have hx₀_ne : ptX k₀ ≠ xR := hA_ne k₀ hk₀A
    have hsub : (A.filter fun k => ptX k = ptX k₀) ⊆ {k₀, n - k₀} := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      have hk_i := Finset.mem_Icc.mp (hA_sub hk.1)
      have hor := eq_or_eq_sub_of_ptX_eq hk_i.1 (by omega) hk₀_i.1 hk₀n hk.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hor
    have hcard_le2 : (A.filter fun k => ptX k = ptX k₀).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (by
        calc ({k₀, n - k₀} : Finset ℕ).card ≤ ({n - k₀} : Finset ℕ).card + 1 :=
              Finset.card_insert_le _ _
          _ = 2 := by simp)
    -- `Q_Φ.eval (ptX k₀) = 0` always holds since `k₀ ∈ A`.
    have hNorm0 : (ceNorm Φ).eval (ptX k₀) = 0 := by
      have hΦ0 := hA_zero k₀ hk₀A
      simp only [ceEval] at hΦ0
      simp only [ceNorm, hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination (Φ.1.eval (ptX k₀) - ptY k₀ * Φ.2.eval (ptX k₀)) * hΦ0 +
        Φ.2.eval (ptX k₀) ^ 2 * hck₀
    have hQ0 : Q_Φ.eval (ptX k₀) = 0 := by
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow] at hNorm0
      have hlin_val : (linR xR).eval (ptX k₀) = ptX k₀ - xR := by simp [linR]
      rw [hlin_val] at hNorm0
      exact (mul_eq_zero.mp hNorm0).resolve_left (pow_ne_zero E (sub_ne_zero.mpr hx₀_ne))
    by_cases h2 : (A.filter fun k => ptX k = ptX k₀).card ≤ 1
    · have hmem : ptX k₀ ∈ Q_Φ.roots := (Polynomial.mem_roots hQ_ne).mpr hQ0
      have hpos : 0 < Q_Φ.roots.count (ptX k₀) := Multiset.count_pos.mpr hmem
      omega
    · have hcard2 : (A.filter fun k => ptX k = ptX k₀).card = 2 := by omega
      have hneg_mem : n - k₀ ∈ A := by
        by_contra hnot
        have hsub1 : (A.filter fun k => ptX k = ptX k₀) ⊆ {k₀} := by
          intro k hk
          have hmem2 := hsub hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2 ⊢
          rcases hmem2 with rfl | rfl
          · rfl
          · exact absurd (Finset.mem_filter.mp hk).1 hnot
        have hle1 : (A.filter fun k => ptX k = ptX k₀).card ≤ 1 := by
          simpa using Finset.card_le_card hsub1
        omega
      have hΦ_pos : Φ.1.eval (ptX k₀) + ptY k₀ * Φ.2.eval (ptX k₀) = 0 := hA_zero k₀ hk₀A
      have hΦ_neg : Φ.1.eval (ptX k₀) - ptY k₀ * Φ.2.eval (ptX k₀) = 0 := by
        have h := hA_zero (n - k₀) hneg_mem
        have hpt := pt_neg hk₀_i.1 hk₀n
        simp only [ceEval] at h
        rw [hpt.1, hpt.2] at h
        linear_combination h
      have hΦ1_zero : Φ.1.eval (ptX k₀) = 0 := by
        have h2a : (2 : ZMod p) * Φ.1.eval (ptX k₀) = 0 := by linear_combination hΦ_pos + hΦ_neg
        exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero_p
      have hΦ2_zero : Φ.2.eval (ptX k₀) = 0 := by
        have h2yb : (2 : ZMod p) * ptY k₀ * Φ.2.eval (ptX k₀) = 0 := by
          linear_combination hΦ_pos - hΦ_neg
        exact (mul_eq_zero.mp h2yb).resolve_left (mul_ne_zero two_ne_zero_p hy₀)
      have hdvd1 : Polynomial.X - Polynomial.C (ptX k₀) ∣ Φ.1 :=
        Polynomial.dvd_iff_isRoot.mpr hΦ1_zero
      have hdvd2 : Polynomial.X - Polynomial.C (ptX k₀) ∣ Φ.2 :=
        Polynomial.dvd_iff_isRoot.mpr hΦ2_zero
      have hdvd_norm : (Polynomial.X - Polynomial.C (ptX k₀)) ^ 2 ∣ linR xR ^ E * Q_Φ := by
        rw [← hfac]
        rcases hdvd1 with ⟨q₁, hq₁⟩
        rcases hdvd2 with ⟨q₂, hq₂⟩
        refine ⟨q₁ ^ 2 - hP * q₂ ^ 2, ?_⟩
        dsimp only [ceNorm]
        rw [hq₁, hq₂]
        ring
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (ptX k₀)) (linR xR) := by
        have hne : xR - ptX k₀ ≠ 0 := sub_ne_zero.mpr hx₀_ne.symm
        refine ⟨Polynomial.C ((xR - ptX k₀)⁻¹), -Polynomial.C ((xR - ptX k₀)⁻¹), ?_⟩
        have hinv : (xR - ptX k₀)⁻¹ * (xR - ptX k₀) = 1 := inv_mul_cancel₀ hne
        have hpoly : Polynomial.C ((xR - ptX k₀)⁻¹) * Polynomial.C (xR - ptX k₀) =
            (1 : (ZMod p)[X]) := by
          rw [← map_mul, hinv, map_one]
        dsimp only [linR]
        simp only [map_sub] at hpoly
        linear_combination hpoly
      have hdvd_Q : (Polynomial.X - Polynomial.C (ptX k₀)) ^ 2 ∣ Q_Φ :=
        (hcop.pow (m := 2) (n := E)).dvd_of_dvd_mul_left hdvd_norm
      have hmult : 2 ≤ Q_Φ.rootMultiplicity (ptX k₀) :=
        (Polynomial.le_rootMultiplicity_iff hQ_ne).mpr hdvd_Q
      rw [Polynomial.count_roots]
      omega
  calc A.card
      = ∑ z ∈ Z, (A.filter fun k => ptX k = z).card := hpart
    _ ≤ ∑ z ∈ Z, Q_Φ.roots.count z := Finset.sum_le_sum hfib_le
    _ ≤ Q_Φ.roots.card := sum_count_le_card Z Q_Φ.roots
    _ ≤ Q_Φ.natDegree := Polynomial.card_roots' Q_Φ

/-! ### General Shift-Flip Counting Theorems on `secp256k1` -/

/-- One-directional upward shift-flip set `{k ∈ S | k + s ∈ S ∧ f k = false ∧ f (k + s) = true}`. -/
def FlipUpSet (S : Finset ℕ) (f : ℕ → Bool) (s : ℕ) : Finset ℕ :=
  S.filter fun k => k + s ∈ S ∧ f k = false ∧ f (k + s) = true

/-- Two-directional shift-flip set `{k ∈ S | k + s ∈ S ∧ f (k + s) ≠ f k}`. -/
def FlipSet (S : Finset ℕ) (f : ℕ → Bool) (s : ℕ) : Finset ℕ :=
  S.filter fun k => k + s ∈ S ∧ f (k + s) ≠ f k

/-- Clean evaluation helper: on any `k ∈ S` with `k + s ∈ S` and `ptX k ≠ ptX s`, if `P / Q`
matches `boolEnc c₀ c₁ (f ·)` at `k` and `k + s`, then `linShiftObs P Q s c` vanishes at `k • G`
whenever `boolEnc c₀ c₁ (f (k + s)) - boolEnc c₀ c₁ (f k) = c`. -/
private theorem linShiftObs_eval_zero_of_diff (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ c : ZMod p) (f : ℕ → Bool) {s k : ℕ}
    (hs1 : 1 ≤ s) (hsn : s < n) (hk1 : 1 ≤ k) (hksn : k + s < n) (hxne : ptX k ≠ ptX s)
    (hm1 : RatMatchesPredAt P Q c₀ c₁ f k)
    (hm2 : RatMatchesPredAt P Q c₀ c₁ f (k + s))
    (hdiff : boolEnc c₀ c₁ (f (k + s)) - boolEnc c₀ c₁ (f k) = c) :
    ceEval (linShiftObs P Q s c) (ptX k) (ptY k) = 0 := by
  set D := max P.totalDegree Q.totalDegree
  set uP : CurveElem := (reduceA P, reduceB P)
  set uQ : CurveElem := (reduceA Q, reduceB Q)
  have hPD : P.totalDegree ≤ D := le_max_left _ _
  have hQD : Q.totalDegree ≤ D := le_max_right _ _
  have hPA : 2 * uP.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le P) (by omega)
  have hPB : uP.2 ≠ 0 → 2 * uP.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le P h) (by omega)
  have hQA : 2 * uQ.1.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le Q) (by omega)
  have hQB : uQ.2 ≠ 0 → 2 * uQ.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (two_mul_natDegree_reduceB_add_three_le Q h) (by omega)
  have hkn : k < n := by omega
  obtain ⟨_, _, _, hck⟩ := pt_spec hk1 hkn
  obtain ⟨_, _, _, hcks⟩ := pt_spec (k := k + s) (by omega) hksn
  have hcoords := secp256k1_add_coords hk1 hkn hs1 hsn hksn hxne
  have hPk_eq : ceEval uP (ptX k) (ptY k) = MvPolynomial.eval ![ptX k, ptY k] P := by
    rw [eval_reduce_eq P hck]; rfl
  have hQk_eq : ceEval uQ (ptX k) (ptY k) = MvPolynomial.eval ![ptX k, ptY k] Q := by
    rw [eval_reduce_eq Q hck]; rfl
  have hPks_eq : ceEval uP (ptX (k + s)) (ptY (k + s)) =
      MvPolynomial.eval ![ptX (k + s), ptY (k + s)] P := by
    rw [eval_reduce_eq P hcks]; rfl
  have hQks_eq : ceEval uQ (ptX (k + s)) (ptY (k + s)) =
      MvPolynomial.eval ![ptX (k + s), ptY (k + s)] Q := by
    rw [eval_reduce_eq Q hcks]; rfl
  have hP1 : MvPolynomial.eval ![ptX k, ptY k] P =
      boolEnc c₀ c₁ (f k) * MvPolynomial.eval ![ptX k, ptY k] Q :=
    (div_eq_iff hm1.1).mp hm1.2
  have hP2 : MvPolynomial.eval ![ptX (k + s), ptY (k + s)] P =
      boolEnc c₀ c₁ (f (k + s)) * MvPolynomial.eval ![ptX (k + s), ptY (k + s)] Q :=
    (div_eq_iff hm2.1).mp hm2.2
  unfold linShiftObs
  dsimp only
  rw [ceEval_sub, ceEval_mul _ _ hck, ceEval_mul _ _ hck,
    ceEval_add, ceEval_scale, Polynomial.eval_C,
    ceEval_liftShift hPA hPB hck hxne,
    ceEval_liftShift hQA hQB hck hxne,
    ← hcoords.1, ← hcoords.2, hPk_eq, hQk_eq, hPks_eq, hQks_eq, hP1, hP2]
  linear_combination
    (ptX k - ptX s) ^ (3 * D) * MvPolynomial.eval ![ptX k, ptY k] Q *
      MvPolynomial.eval ![ptX (k + s), ptY (k + s)] Q * hdiff

/-- **Sharp One-Directional Shift-Flip Rational Bound (Zero Bad Points When `s ∉ A`):**
For ANY `P, Q ∈ 𝔽_p[X, Y]`, ANY `c₀ ≠ c₁ ∈ 𝔽_p`, ANY Boolean predicate `f : ℕ → Bool`, ANY shift
`1 ≤ s < n`, and ANY subset `A ⊆ FlipUpSet S f s` with `s ∉ A`:
**`A.card ≤ 6 * max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_shift_flipUp_rat_bound_clean (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁) (f : ℕ → Bool) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (S A : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ f k)
    (hA_sub : A ⊆ FlipUpSet S f s) (hs_not : s ∉ A) :
    A.card ≤ 6 * max P.totalDegree Q.totalDegree := by
  by_cases hA_empty : A = ∅
  · rw [hA_empty, Finset.card_empty]; exact Nat.zero_le _
  have hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0 := by
    obtain ⟨k₀, hk₀A⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
    have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp (hA_sub hk₀A)).1
    have hk₀_i := Finset.mem_Icc.mp (hS_sub hk₀S)
    obtain ⟨_, _, _, hc₀⟩ := pt_spec hk₀_i.1 (by omega)
    have hQ0 : MvPolynomial.eval ![ptX k₀, ptY k₀] Q ≠ 0 := (hS_match k₀ hk₀S).1
    by_contra hboth
    push Not at hboth
    apply hQ0
    rw [eval_reduce_eq Q hc₀, hboth.1, hboth.2]
    simp
  have hc_pos : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr hc.symm
  obtain ⟨Q_Φ, hQ_fac, hQ_Φ_ne, hQ_deg⟩ := linShiftObs_norm_factor P Q hs1 hsn hc_pos hQ_ne
  have hA_icc : A ⊆ Finset.Icc 1 (n - 1) :=
    fun k hk => hS_sub (Finset.mem_filter.mp (hA_sub hk)).1
  have hA_ne : ∀ k ∈ A, ptX k ≠ ptX s := by
    intro k hk hX
    have hkF := Finset.mem_filter.mp (hA_sub hk)
    have hk_i := Finset.mem_Icc.mp (hS_sub hkF.1)
    have hks_i := Finset.mem_Icc.mp (hS_sub hkF.2.1)
    rcases eq_or_eq_sub_of_ptX_eq hk_i.1 (by omega) hs1 hsn hX with rfl | hneg
    · exact hs_not hk
    · omega
  have hA_zero : ∀ k ∈ A, ceEval (linShiftObs P Q s (c₁ - c₀)) (ptX k) (ptY k) = 0 := by
    intro k hk
    have hkF := Finset.mem_filter.mp (hA_sub hk)
    have hk_i := Finset.mem_Icc.mp (hS_sub hkF.1)
    have hks_i := Finset.mem_Icc.mp (hS_sub hkF.2.1)
    refine linShiftObs_eval_zero_of_diff P Q c₀ c₁ (c₁ - c₀) f hs1 hsn hk_i.1 (by omega)
      (hA_ne k hk) (hS_match k hkF.1) (hS_match (k + s) hkF.2.1) ?_
    rw [hkF.2.2.1, hkF.2.2.2]; rfl
  exact le_trans
    (ce_vanishing_card_le_quot_natDegree _ (ptX s) _ Q_Φ hQ_fac hQ_Φ_ne A hA_icc hA_ne hA_zero)
    hQ_deg

/-- **General One-Directional Shift-Flip Rational Bound (`FlipUpSet`):**
`(FlipUpSet S f s).card ≤ 6 * max P.totalDegree Q.totalDegree + 1`. -/
theorem secp256k1_shift_flipUp_rat_bound (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁) (f : ℕ → Bool) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ f k) :
    (FlipUpSet S f s).card ≤ 6 * max P.totalDegree Q.totalDegree + 1 := by
  have hclean := secp256k1_shift_flipUp_rat_bound_clean P Q c₀ c₁ hc f hs1 hsn S
    ((FlipUpSet S f s).erase s) hS_sub hS_match (Finset.erase_subset s _) (Finset.notMem_erase s _)
  have herase : (FlipUpSet S f s).card ≤ ((FlipUpSet S f s).erase s).card + 1 := by
    by_cases hs : s ∈ FlipUpSet S f s
    · rw [Finset.card_erase_of_mem hs]; have := Finset.card_pos.mpr ⟨s, hs⟩; omega
    · rw [Finset.erase_eq_of_notMem hs]; omega
  omega

/-- **Sharp Two-Directional Squared Shift-Flip Rational Bound (Zero Bad Points When `s ∉ A`):**
For ANY `P, Q ∈ 𝔽_p[X, Y]`, ANY `c₀ ≠ c₁ ∈ 𝔽_p`, ANY Boolean predicate `f : ℕ → Bool`, ANY shift
`1 ≤ s < n`, and ANY subset `A ⊆ FlipSet S f s` with `s ∉ A`:
**`A.card ≤ 12 * max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_shift_flip_rat_bound_clean (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁) (f : ℕ → Bool) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (S A : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ f k)
    (hA_sub : A ⊆ FlipSet S f s) (hs_not : s ∉ A) :
    A.card ≤ 12 * max P.totalDegree Q.totalDegree := by
  by_cases hA_empty : A = ∅
  · rw [hA_empty, Finset.card_empty]; exact Nat.zero_le _
  have hQ_ne : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0 := by
    obtain ⟨k₀, hk₀A⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
    have hk₀S : k₀ ∈ S := (Finset.mem_filter.mp (hA_sub hk₀A)).1
    have hk₀_i := Finset.mem_Icc.mp (hS_sub hk₀S)
    obtain ⟨_, _, _, hc₀⟩ := pt_spec hk₀_i.1 (by omega)
    have hQ0 : MvPolynomial.eval ![ptX k₀, ptY k₀] Q ≠ 0 := (hS_match k₀ hk₀S).1
    by_contra hboth
    push Not at hboth
    apply hQ0
    rw [eval_reduce_eq Q hc₀, hboth.1, hboth.2]
    simp
  obtain ⟨Q_sq, hQ_fac, hQ_sq_ne, hQ_deg⟩ := sqShiftObs_norm_factor P Q hs1 hsn hc hQ_ne
  have hA_icc : A ⊆ Finset.Icc 1 (n - 1) :=
    fun k hk => hS_sub (Finset.mem_filter.mp (hA_sub hk)).1
  have hA_ne : ∀ k ∈ A, ptX k ≠ ptX s := by
    intro k hk hX
    have hkF := Finset.mem_filter.mp (hA_sub hk)
    have hk_i := Finset.mem_Icc.mp (hS_sub hkF.1)
    have hks_i := Finset.mem_Icc.mp (hS_sub hkF.2.1)
    rcases eq_or_eq_sub_of_ptX_eq hk_i.1 (by omega) hs1 hsn hX with rfl | hneg
    · exact hs_not hk
    · omega
  have hA_zero : ∀ k ∈ A, ceEval (sqShiftObs P Q s c₀ c₁) (ptX k) (ptY k) = 0 := by
    intro k hk
    have hkF := Finset.mem_filter.mp (hA_sub hk)
    have hk_i := Finset.mem_Icc.mp (hS_sub hkF.1)
    have hks_i := Finset.mem_Icc.mp (hS_sub hkF.2.1)
    obtain ⟨_, _, _, hck⟩ := pt_spec hk_i.1 (by omega)
    rw [sqShiftObs_eq_mul_linShiftObs, ceEval_mul _ _ hck]
    cases hfk : f k <;> cases hfks : f (k + s)
    · exact absurd (hfks.trans hfk.symm) hkF.2.2
    · have h1 := linShiftObs_eval_zero_of_diff P Q c₀ c₁ (c₁ - c₀) f hs1 hsn hk_i.1 (by omega)
        (hA_ne k hk) (hS_match k hkF.1) (hS_match (k + s) hkF.2.1) (by rw [hfk, hfks]; rfl)
      rw [h1, zero_mul]
    · have h2 := linShiftObs_eval_zero_of_diff P Q c₀ c₁ (-(c₁ - c₀)) f hs1 hsn hk_i.1 (by omega)
        (hA_ne k hk) (hS_match k hkF.1) (hS_match (k + s) hkF.2.1)
        (by rw [hfk, hfks]; simp only [boolEnc, Bool.false_eq_true, ↓reduceIte]; ring)
      rw [h2, mul_zero]
    · exact absurd (hfks.trans hfk.symm) hkF.2.2
  exact le_trans
    (ce_vanishing_card_le_quot_natDegree _ (ptX s) _ Q_sq hQ_fac hQ_sq_ne A hA_icc hA_ne hA_zero)
    hQ_deg

/-- **General Two-Directional Shift-Flip Rational Bound (`secp256k1_shift_flip_rat_bound`):**
For ANY `P, Q ∈ 𝔽_p[X, Y]`, ANY two distinct encodings `c₀ ≠ c₁ ∈ 𝔽_p`, ANY Boolean predicate
`f : ℕ → Bool`, ANY shift `1 ≤ s < n`, and ANY subset `S ⊆ Icc 1 (n - 1)` on which `P / Q` matches
`boolEnc c₀ c₁ (f ·)`:
**`(FlipSet S f s).card ≤ 12 * max P.totalDegree Q.totalDegree + 1`**! -/
theorem secp256k1_shift_flip_rat_bound (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁) (f : ℕ → Bool) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ f k) :
    (FlipSet S f s).card ≤ 12 * max P.totalDegree Q.totalDegree + 1 := by
  have hclean := secp256k1_shift_flip_rat_bound_clean P Q c₀ c₁ hc f hs1 hsn S
    ((FlipSet S f s).erase s) hS_sub hS_match (Finset.erase_subset s _) (Finset.notMem_erase s _)
  have herase : (FlipSet S f s).card ≤ ((FlipSet S f s).erase s).card + 1 := by
    by_cases hs : s ∈ FlipSet S f s
    · rw [Finset.card_erase_of_mem hs]; have := Finset.card_pos.mpr ⟨s, hs⟩; omega
    · rw [Finset.erase_eq_of_notMem hs]; omega
  omega

/-! ## 4. Uniform Disjoint Shift-`2^j` Pairing Across ALL `j : Fin 256` -/

/-- Every shift `2 ^ j` (`j : Fin 256`, including `j = 255`) lies strictly inside `{1, ..., n - 1}`
because `2 ^ 255 < Secp256k1.n`. -/
theorem two_pow_mem_range (j : Fin 256) : 1 ≤ 2 ^ j.val ∧ 2 ^ j.val < n := by
  refine ⟨Nat.one_le_pow j.val 2 (by decide), ?_⟩
  have hle : 2 ^ j.val ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : 2 ^ 255 < n := by decide
  omega

/-- Adding `2 ^ j` to any `k` with `k.testBit j = false` produces ZERO carry out of bit `j`:
it flips bit `j` to `true` and leaves every other bit `i ≠ j` untouched! -/
theorem testBit_add_two_pow_of_false {k j : ℕ} (h : k.testBit j = false) (i : ℕ) :
    (k + 2 ^ j).testBit i = if i = j then true else k.testBit i := by
  have hdiv_mod : (k / 2 ^ j) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
    omega
  have hpos_j : 0 < 2 ^ j := Nat.pow_pos (by decide : 0 < 2)
  have hpos_i : 0 < 2 ^ i := Nat.pow_pos (by decide : 0 < 2)
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.add_div_right _ hpos_j]
    omega
  · simp only [hij, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · -- `i < j`: `2^j = 2^i * (2 * 2^(j - i - 1))`, adding an even multiple of `2^i`.
      have hpow : 2 ^ j = 2 ^ i * (2 * 2 ^ (j - i - 1)) := by
        have h1 : j = i + (1 + (j - i - 1)) := by omega
        conv_lhs => rw [h1, pow_add, pow_add, pow_one]
      rw [hpow, mul_comm (2 ^ i), Nat.add_mul_div_right _ _ hpos_i]
      have hmod : (k / 2 ^ i + 2 * 2 ^ (j - i - 1)) % 2 = (k / 2 ^ i) % 2 := by omega
      rw [hmod]
    · -- `j < i`: `k % 2^(j + 1) < 2^j`, so `(k + 2^j) / 2^(j + 1) = k / 2^(j + 1)`.
      have hrem : k % 2 ^ (j + 1) < 2 ^ j := by
        have h1 : k % 2 ^ (j + 1) = k % 2 ^ j + 2 ^ j * ((k / 2 ^ j) % 2) := by
          rw [pow_succ, Nat.mod_mul]
        rw [hdiv_mod, mul_zero, add_zero] at h1
        rw [h1]
        exact Nat.mod_lt k hpos_j
      have hdiv_succ : (k + 2 ^ j) / 2 ^ (j + 1) = k / 2 ^ (j + 1) := by
        have hpos_s : 0 < 2 ^ (j + 1) := Nat.pow_pos (by decide : 0 < 2)
        have hk_eq : k = 2 ^ (j + 1) * (k / 2 ^ (j + 1)) + k % 2 ^ (j + 1) :=
          (Nat.div_add_mod k (2 ^ (j + 1))).symm
        have hadd_eq : k + 2 ^ j =
            (k % 2 ^ (j + 1) + 2 ^ j) + 2 ^ (j + 1) * (k / 2 ^ (j + 1)) := by
          omega
        rw [hadd_eq, mul_comm (2 ^ (j + 1)), Nat.add_mul_div_right _ _ hpos_s]
        have h2pow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
        have hsmall : (k % 2 ^ (j + 1) + 2 ^ j) / 2 ^ (j + 1) = 0 :=
          Nat.div_eq_of_lt (by omega)
        rw [hsmall, zero_add]
      have hpow : 2 ^ i = 2 ^ (j + 1) * 2 ^ (i - (j + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_succ]

/-- For every `j : Fin 256` and `k` with `k.testBit j = false`, shifting by `2 ^ j` flips
`keyBit j` upward from `false` to `true`. -/
theorem keyBit_shift_flips (j : Fin 256) {k : ℕ} (hk : k.testBit j.val = false) :
    keyBit j k = false ∧ keyBit j (k + 2 ^ j.val) = true := by
  refine ⟨hk, ?_⟩
  unfold keyBit
  rw [testBit_add_two_pow_of_false hk j.val]
  simp

/-- For EVERY mask `r : Fin 256 → Bool`, every set bit `j` (`r j = true`), and every `k` with
`k.testBit j = false`, shifting `k ↦ k + 2 ^ j` flips `glBit r` (`innerProdMod2 (encodeNat 256 k) r`). -/
theorem glBit_shift_flips (r : Fin 256 → Bool) (j : Fin 256) (hrj : r j = true)
    {k : ℕ} (hk : k.testBit j.val = false) :
    glBit r (k + 2 ^ j.val) = !(glBit r k) := by
  have henc : encodeNat 256 (k + 2 ^ j.val) =
      fun i : Fin 256 => xor (encodeNat 256 k i) (basisVec j i) := by
    funext i
    unfold encodeNat basisVec
    rw [testBit_add_two_pow_of_false hk i.val]
    by_cases hij : i = j
    · subst hij
      simp [hk]
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hval]
  unfold glBit
  rw [henc, innerProdMod2_xor_left, innerProdMod2_comm (basisVec j) r, innerProdMod2_basisVec, hrj]
  cases innerProdMod2 (encodeNat 256 k) r <;> rfl

/-- The lower endpoints of all disjoint `(k, k + 2 ^ j)` pairs lying completely inside
`Icc 1 (n - 1)` for bit `j : Fin 256`. -/
def bitShiftPairs (j : Fin 256) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun k => k.testBit j.val = false ∧ k + 2 ^ j.val < n

/-- The shift point `2 ^ j` NEVER lies in `bitShiftPairs j` (since `(2 ^ j).testBit j = true`),
so zero chord-addition bad points ever arise! -/
theorem two_pow_notMem_bitShiftPairs (j : Fin 256) : 2 ^ j.val ∉ bitShiftPairs j := by
  simp [bitShiftPairs, Nat.testBit_two_pow_self]

/-- **Uniform Disjoint Shift-`2^j` Pair Pigeonhole Across ALL `j : Fin 256`:**
For EVERY `j : Fin 256` (`0 ≤ j ≤ 255`, including MSB `j = 255`!) and EVERY subset
`S ⊆ Icc 1 (n - 1)`, the number of unpaired scalars in `Icc 1 (n - 1)` is at most
`(2 ^ 256 - n) + 1 < 2 ^ 129 + 1`, forcing:
`2 * S.card ≤ (n - 1) + (2 ^ 256 - n + 1) + 2 * |{k ∈ bitShiftPairs j | k ∈ S ∧ k + 2^j ∈ S}|`! -/
theorem bitShiftPairs_pigeonhole (j : Fin 256) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1)) :
    2 * S.card ≤
      (n - 1) + (2 ^ 256 - n + 1) +
        2 * ((bitShiftPairs j).filter fun k => k ∈ S ∧ k + 2 ^ j.val ∈ S).card := by
  let U := Finset.Icc 1 (n - 1)
  let P₀ := bitShiftPairs j
  let P₁ := P₀.image fun k => k + 2 ^ j.val
  let Unp := U \ (P₀ ∪ P₁)
  have hP₀_sub : P₀ ⊆ U := Finset.filter_subset _ _
  have hP₁_sub : P₁ ⊆ U := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨k, hk, rfl⟩
    simp only [P₀, bitShiftPairs, Finset.mem_filter, Finset.mem_Icc] at hk
    simp only [U, Finset.mem_Icc]
    exact ⟨Nat.le_add_right_of_le hk.1.1, by omega⟩
  have hP₁_card : P₁.card = P₀.card :=
    Finset.card_image_of_injective _ fun a b h => by omega
  have hdisj_P : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]
    intro m hm₀ hm₁
    rw [Finset.mem_image] at hm₁
    rcases hm₁ with ⟨k, hk, rfl⟩
    have hm_f : (k + 2 ^ j.val).testBit j.val = false :=
      (Finset.mem_filter.mp hm₀).2.1
    have hk_f : k.testBit j.val = false := (Finset.mem_filter.mp hk).2.1
    have htrue := (keyBit_shift_flips j hk_f).2
    unfold keyBit at htrue
    rw [htrue] at hm_f
    exact Bool.noConfusion hm_f
  have hU_card : U.card = 2 * P₀.card + Unp.card := by
    have hunion : (P₀ ∪ P₁) ∪ Unp = U :=
      Finset.union_sdiff_of_subset (Finset.union_subset hP₀_sub hP₁_sub)
    have hdisj_u : Disjoint (P₀ ∪ P₁) Unp := Finset.disjoint_sdiff
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_P,
      hP₁_card] at hc
    omega
  have hU_val : U.card = n - 1 := by simp only [U, Nat.card_Icc]; omega
  -- Bound `Unp.card ≤ (2 ^ 256 - n) + 1`.
  have hUnp_le : Unp.card ≤ 2 ^ 256 - n + 1 := by
    let UnpF := Unp.filter fun m => m.testBit j.val = false
    let UnpT := Unp.filter fun m => m.testBit j.val = true
    have hUnp_split : Unp.card = UnpF.card + UnpT.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext m
        simp only [UnpF, UnpT, Finset.mem_union, Finset.mem_filter]
        cases hm : m.testBit j.val <;> simp
      · rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [UnpF, UnpT, Finset.mem_filter] at h1 h2
        rw [h1.2] at h2
        exact Bool.noConfusion h2.2
    have hUnpF_le : UnpF.card ≤ 2 ^ 256 - n := by
      have hinj : UnpF.card ≤ (Finset.Ico n (2 ^ 256)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m + 2 ^ j.val) ?_ ?_
        · intro m hm
          simp only [UnpF, Unp, U, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff,
            Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico] at hm ⊢
          rcases hm with ⟨⟨⟨hm1, hmn⟩, hnot⟩, hm_false⟩
          have hge_n : n ≤ m + 2 ^ j.val := by
            by_contra hlt
            push Not at hlt
            apply hnot
            left
            simp only [P₀, bitShiftPairs, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hm1, hmn⟩, hm_false, hlt⟩
          have hlt_256 : m + 2 ^ j.val < 2 ^ 256 := by
            have hn256 : n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
            have hm256 : m < 2 ^ 256 := by omega
            have hdiv_mod : (m / 2 ^ j.val) % 2 = 0 := by
              rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hm_false
              omega
            have hpos_j : 0 < 2 ^ j.val := Nat.pow_pos (by decide : 0 < 2)
            have hrem : m % 2 ^ (j.val + 1) < 2 ^ j.val := by
              have h1 : m % 2 ^ (j.val + 1) =
                  m % 2 ^ j.val + 2 ^ j.val * ((m / 2 ^ j.val) % 2) := by
                rw [pow_succ, Nat.mod_mul]
              rw [hdiv_mod, mul_zero, add_zero] at h1
              rw [h1]
              exact Nat.mod_lt m hpos_j
            have hpow256 : 2 ^ 256 = 2 ^ (j.val + 1) * 2 ^ (256 - (j.val + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            have hpos_s : 0 < 2 ^ (j.val + 1) := Nat.pow_pos (by decide : 0 < 2)
            have hq_lt : m / 2 ^ (j.val + 1) < 2 ^ (256 - (j.val + 1)) := by
              rw [Nat.div_lt_iff_lt_mul hpos_s]
              simpa only [mul_comm, ← hpow256] using hm256
            have hq_le : (m / 2 ^ (j.val + 1) + 1) * 2 ^ (j.val + 1) ≤ 2 ^ 256 := by
              rw [hpow256, mul_comm (2 ^ (j.val + 1))]
              exact Nat.mul_le_mul_right _ hq_lt
            have hm_eq : m = 2 ^ (j.val + 1) * (m / 2 ^ (j.val + 1)) + m % 2 ^ (j.val + 1) :=
              (Nat.div_add_mod m (2 ^ (j.val + 1))).symm
            have hdist : (m / 2 ^ (j.val + 1) + 1) * 2 ^ (j.val + 1) =
                2 ^ (j.val + 1) * (m / 2 ^ (j.val + 1)) + 2 ^ (j.val + 1) := by ring
            have hpow_s : 2 ^ (j.val + 1) = 2 ^ j.val + 2 ^ j.val := by rw [pow_succ]; omega
            omega
          exact ⟨hge_n, hlt_256⟩
        · intro a _ b _ h; dsimp only at h; omega
      simpa only [Nat.card_Ico] using hinj
    have hUnpT_le : UnpT.card ≤ 1 := by
      have hsub1 : UnpT ⊆ {2 ^ j.val} := by
        intro m hm
        simp only [UnpT, Unp, U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
        rcases hm with ⟨⟨⟨hm1, hmn⟩, hnot⟩, hm_true⟩
        have hpos_j : 0 < 2 ^ j.val := Nat.pow_pos (by decide : 0 < 2)
        have hdiv_mod : (m / 2 ^ j.val) % 2 = 1 := by
          rwa [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hm_true
        have hge : 2 ^ j.val ≤ m := by
          have hq_pos : 1 ≤ m / 2 ^ j.val :=
            Nat.pos_of_ne_zero fun h0 => by simp [h0] at hdiv_mod
          have := Nat.mul_le_mul_left (2 ^ j.val) hq_pos
          have hdm := Nat.div_add_mod m (2 ^ j.val)
          omega
        set k := m - 2 ^ j.val
        have hk_add : k + 2 ^ j.val = m := Nat.sub_add_cancel hge
        have hk_false : k.testBit j.val = false := by
          have hdiv_k : k / 2 ^ j.val + 1 = m / 2 ^ j.val := by
            rw [← Nat.add_div_right k hpos_j, hk_add]
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
          omega
        by_cases hk0 : k = 0
        · omega
        · exfalso
          apply hnot
          right
          rw [Finset.mem_image]
          refine ⟨k, ?_, hk_add⟩
          simp only [P₀, bitShiftPairs, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hk_false, by omega⟩
      simpa using Finset.card_le_card hsub1
    omega
  -- Split `S` across `P₀`, `P₁`, and `Unp`.
  let S₀ := P₀.filter fun k => k ∈ S
  let S₁' := P₀.filter fun k => k + 2 ^ j.val ∈ S
  let S₁ := P₁.filter fun m => m ∈ S
  let Su := Unp.filter fun m => m ∈ S
  have hS₁_card : S₁.card = S₁'.card := by
    refine Finset.card_bij (fun m _ => m - 2 ^ j.val) ?_ ?_ ?_
    · intro m hm
      simp only [S₁, P₁, Finset.mem_filter, Finset.mem_image] at hm
      rcases hm with ⟨⟨k, hk, rfl⟩, hmem⟩
      simp only [S₁', Finset.mem_filter, Nat.add_sub_cancel]
      exact ⟨hk, hmem⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [S₁, P₁, Finset.mem_filter, Finset.mem_image] at hm₁ hm₂
      rcases hm₁ with ⟨⟨k₁, _, rfl⟩, _⟩
      rcases hm₂ with ⟨⟨k₂, _, rfl⟩, _⟩
      omega
    · intro k hk
      simp only [S₁', Finset.mem_filter] at hk
      refine ⟨k + 2 ^ j.val, ?_, Nat.add_sub_cancel k (2 ^ j.val)⟩
      simp only [S₁, P₁, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, hk.1, rfl⟩, hk.2⟩
  have hS_split : S.card = S₀.card + S₁.card + Su.card := by
    have hunion : S = (S₀ ∪ S₁) ∪ Su := by
      ext m
      simp only [S₀, S₁, Su, Unp, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro hm
        have hmU : m ∈ U := hS_sub hm
        by_cases h0 : m ∈ P₀
        · exact Or.inl (Or.inl ⟨h0, hm⟩)
        · by_cases h1 : m ∈ P₁
          · exact Or.inl (Or.inr ⟨h1, hm⟩)
          · exact Or.inr ⟨⟨hmU, fun h => h.elim h0 h1⟩, hm⟩
      · rintro ((⟨_, hm⟩ | ⟨_, hm⟩) | ⟨_, hm⟩) <;> exact hm
    have hdisj01 : Disjoint S₀ S₁ :=
      hdisj_P.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj_su : Disjoint (S₀ ∪ S₁) Su := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [S₀, S₁, Su, Unp, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at h1 h2
      rcases h1 with ⟨hp, _⟩ | ⟨hp, _⟩
      · exact h2.1.2 (Or.inl hp)
      · exact h2.1.2 (Or.inr hp)
    rw [hunion, Finset.card_union_of_disjoint hdisj_su, Finset.card_union_of_disjoint hdisj01]
  have hSu_le : Su.card ≤ Unp.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hie := Finset.card_union_add_card_inter S₀ S₁'
  have hunion_le : (S₀ ∪ S₁').card ≤ P₀.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter_eq : S₀ ∩ S₁' = (bitShiftPairs j).filter fun k => k ∈ S ∧ k + 2 ^ j.val ∈ S := by
    ext k
    simp only [S₀, S₁', P₀, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩⟩
  rw [hinter_eq] at hie
  omega

/-! ## 5. Closing ALL 256 Private-Key Bits `j : Fin 256` (Including Negation-Invariant Bit `1`!) -/

/-- **Master All-256-Bits Rational Advantage Bound on `secp256k1`:**
For EVERY private-key bit `j : Fin 256` (`0 ≤ j ≤ 255`), EVERY two distinct field encodings
`c₀ ≠ c₁ ∈ 𝔽_p`, EVERY rational function `P / Q`, and EVERY subset `S ⊆ Icc 1 (n - 1)` of size
`≥ (n - 1) / 2 + E` on which `P / Q` computes `boolEnc c₀ c₁ (keyBit j k)` without dividing by zero:
**`2 * E ≤ (2 ^ 256 - n + 1) + 12 * max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_all_bits_rat_advantage_bound (j : Fin 256)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (E : ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ (keyBit j) k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    2 * E ≤ (2 ^ 256 - n + 1) + 12 * max P.totalDegree Q.totalDegree := by
  have hn_odd : n % 2 = 1 := by decide
  have hshift := two_pow_mem_range j
  set A := (bitShiftPairs j).filter fun k => k ∈ S ∧ k + 2 ^ j.val ∈ S
  have hpig : 2 * S.card ≤ (n - 1) + (2 ^ 256 - n + 1) + 2 * A.card :=
    bitShiftPairs_pigeonhole j S hS_sub
  have hA_sub : A ⊆ FlipUpSet S (keyBit j) (2 ^ j.val) := by
    intro k hk
    simp only [A, bitShiftPairs, FlipUpSet, Finset.mem_filter] at hk ⊢
    rcases hk with ⟨⟨_, hk_false, _⟩, hkS, hksS⟩
    exact ⟨hkS, hksS, keyBit_shift_flips j hk_false⟩
  have hs_not : 2 ^ j.val ∉ A := fun h =>
    two_pow_notMem_bitShiftPairs j (Finset.mem_filter.mp h).1
  have hA_le := secp256k1_shift_flipUp_rat_bound_clean P Q c₀ c₁ hc (keyBit j)
    hshift.1 hshift.2 S A hS_sub hS_match hA_sub hs_not
  omega

/-- **Master All-256-Bits Polynomial Advantage Bound on `secp256k1` (`Q = 1`):**
`2 * E ≤ (2 ^ 256 - n + 1) + 12 * P.totalDegree`. -/
theorem secp256k1_all_bits_poly_advantage_bound (j : Fin 256)
    (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (E : ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesPredAt P c₀ c₁ (keyBit j) k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    2 * E ≤ (2 ^ 256 - n + 1) + 12 * P.totalDegree := by
  have h := secp256k1_all_bits_rat_advantage_bound j P 1 c₀ c₁ hc S E hS_sub
    (fun k hk => ⟨by simp, by rw [map_one, div_one]; exact hS_match k hk⟩) hadv
  simp only [MvPolynomial.totalDegree_one] at h
  rwa [max_eq_left (Nat.zero_le _)] at h

private theorem bound_bits_tiny : (2 ^ 256 - n + 1) + 12 * 2 ^ 188 < 2 * 2 ^ 191 := by decide
private theorem bound_bits_exact : (2 ^ 256 - n + 1) + 12 * 2 ^ 252 < 2 * ((n - 1) / 2) := by decide
private theorem bound_gl_tiny : (2 ^ 256 - n + 1) + 24 * 2 ^ 187 < 2 * 2 ^ 191 := by decide
private theorem bound_gl_exact : (2 ^ 256 - n + 1) + 24 * 2 ^ 251 < 2 * ((n - 1) / 2) := by decide

/-! ### 5a. Tiny-Advantage (`1/2 + 2^-64`) Floors for ALL 256 Bits -/

/-- **All-256-Bits Tiny-Advantage Rational Degree Floor (`1/2 + 2^-64` correlation):**
For EVERY bit `j : Fin 256` and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, achieving `1/2 + 2^-64` accuracy
(`(n - 1) / 2 + 2 ^ 191 ≤ S.card`) forces **`2 ^ 188 < max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_all_bits_tiny_adv_rat_degree (j : Fin 256)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ (keyBit j) k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 188 < max P.totalDegree Q.totalDegree := by
  have h := secp256k1_all_bits_rat_advantage_bound j P Q c₀ c₁ hc S (2 ^ 191) hS_sub hS_match hadv
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hle) _) bound_bits_tiny)

/-- **All-256-Bits Tiny-Advantage Division-Circuit Depth Floor (`1/2 + 2^-64` correlation):**
For EVERY bit `j : Fin 256` and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, every `RatArithCircuit` **with
division (`/`) gates** achieving `1/2 + 2^-64` correlation must have **`189 ≤ C.depth`**! -/
theorem secp256k1_all_bits_tiny_adv_rat_depth (j : Fin 256) (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.evalOpt (ptX k) (ptY k) = some (boolEnc c₀ c₁ (keyBit j k)))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    189 ≤ C.depth := by
  have hrat : ∀ k ∈ S, RatMatchesPredAt C.toRat.1 C.toRat.2 c₀ c₁ (keyBit j) k := fun k hk =>
    C.evalOpt_eq_div (ptX k) (ptY k) (boolEnc c₀ c₁ (keyBit j k)) (hS_match k hk)
  have hgt := secp256k1_all_bits_tiny_adv_rat_degree j C.toRat.1 C.toRat.2 c₀ c₁ hc S hS_sub
    hrat hadv
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **All-256-Bits Tiny-Advantage Polynomial Degree Floor (`1/2 + 2^-64` correlation):**
For EVERY bit `j : Fin 256` and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, achieving `1/2 + 2^-64` accuracy
forces **`2 ^ 188 < P.totalDegree`**! -/
theorem secp256k1_all_bits_tiny_adv_poly_degree (j : Fin 256)
    (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesPredAt P c₀ c₁ (keyBit j) k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 188 < P.totalDegree := by
  have h := secp256k1_all_bits_poly_advantage_bound j P c₀ c₁ hc S (2 ^ 191) hS_sub hS_match hadv
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hle) _) bound_bits_tiny)

/-- **All-256-Bits Tiny-Advantage Free-Addition `ArithCircuit.mulDepth` Floor (`1/2 + 2^-64`):**
Even with FREE unbounded-depth `+` and `-` gates, for EVERY bit `j : Fin 256` and EVERY encoding
`c₀ ≠ c₁ ∈ 𝔽_p`, `1/2 + 2^-64` correlation forces **`189 ≤ C.mulDepth`**! -/
theorem secp256k1_all_bits_tiny_adv_poly_mulDepth (j : Fin 256) (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.eval (ptX k) (ptY k) = boolEnc c₀ c₁ (keyBit j k))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    189 ≤ C.mulDepth := by
  have hpoly : ∀ k ∈ S, PolyMatchesPredAt C.toPoly c₀ c₁ (keyBit j) k := fun k hk => by
    unfold PolyMatchesPredAt
    rw [← C.eval_eq_toPoly]
    exact hS_match k hk
  have hgt := secp256k1_all_bits_tiny_adv_poly_degree j C.toPoly c₀ c₁ hc S hS_sub hpoly hadv
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### 5b. Exact Floors for ALL 256 Bits -/

/-- **All-256-Bits Exact Rational Degree Floor:**
For EVERY bit `j : Fin 256` and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, exact computation on all nonzero
points of `⟨G⟩` forces **`2 ^ 252 < max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_all_bits_exact_rat_degree (j : Fin 256)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesPredAt P Q c₀ c₁ (keyBit j) k) :
    2 ^ 252 < max P.totalDegree Q.totalDegree := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  have h := secp256k1_all_bits_rat_advantage_bound j P Q c₀ c₁ hc (Finset.Icc 1 (n - 1))
    ((n - 1) / 2) (Finset.Subset.refl _)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact hPQ k hk.1 (by omega))
    (by rw [hcard]; omega)
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hle) _) bound_bits_exact)

/-- **All-256-Bits Exact Division-Circuit Depth Floor:**
For EVERY bit `j : Fin 256` and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, every `RatArithCircuit` **with
division (`/`) gates** computing exact `keyBit j` must have **`253 ≤ C.depth`**! -/
theorem secp256k1_all_bits_exact_rat_depth (j : Fin 256) (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.evalOpt (ptX k) (ptY k) = some (boolEnc c₀ c₁ (keyBit j k))) :
    253 ≤ C.depth := by
  have hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesPredAt C.toRat.1 C.toRat.2 c₀ c₁ (keyBit j) k :=
    fun k hk1 hkn => C.evalOpt_eq_div (ptX k) (ptY k) (boolEnc c₀ c₁ (keyBit j k)) (hC k hk1 hkn)
  have hgt := secp256k1_all_bits_exact_rat_degree j C.toRat.1 C.toRat.2 c₀ c₁ hc hPQ
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **All-256-Bits Exact Polynomial Degree Floor:**
For EVERY bit `j : Fin 256` and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, exact polynomial computation forces
**`2 ^ 252 < P.totalDegree`**! -/
theorem secp256k1_all_bits_exact_poly_degree (j : Fin 256)
    (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hP : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesPredAt P c₀ c₁ (keyBit j) k) :
    2 ^ 252 < P.totalDegree := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  have h := secp256k1_all_bits_poly_advantage_bound j P c₀ c₁ hc (Finset.Icc 1 (n - 1))
    ((n - 1) / 2) (Finset.Subset.refl _)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact hP k hk.1 (by omega))
    (by rw [hcard]; omega)
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hle) _) bound_bits_exact)

/-- **All-256-Bits Exact Free-Addition `ArithCircuit.mulDepth` Floor:**
Even with FREE unbounded-depth `+` and `-` gates, for EVERY bit `j : Fin 256`, exact `ArithCircuit`
computation forces **`253 ≤ C.mulDepth`**! -/
theorem secp256k1_all_bits_exact_poly_mulDepth (j : Fin 256) (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.eval (ptX k) (ptY k) = boolEnc c₀ c₁ (keyBit j k)) :
    253 ≤ C.mulDepth := by
  have hpoly : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesPredAt C.toPoly c₀ c₁ (keyBit j) k :=
    fun k hk1 hkn => by
      unfold PolyMatchesPredAt
      rw [← C.eval_eq_toPoly]
      exact hC k hk1 hkn
  have hgt := secp256k1_all_bits_exact_poly_degree j C.toPoly c₀ c₁ hc hpoly
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### 5c. Explicit Sealing of Negation-Invariant Bit `1` (`PTFFloor` Contrast) -/

/-- **Negation-Invariance of Bit `1` on `secp256k1`:**
Because `Secp256k1.n ≡ 1 (mod 4)`, bit `1` (`k.testBit 1`) is identically invariant under point
negation `k ↦ n - k` for every `1 ≤ k < n` — escaping every negation-based obstruction (including
`RationalBitFloor`'s involution and `PTFFloor`'s `x`-only/separable obstructions). -/
theorem secp256k1_bit1_negation_invariant {k : ℕ} (_hk1 : 1 ≤ k) (hkn : k < n) :
    keyBit ⟨1, by decide⟩ (n - k) = keyBit ⟨1, by decide⟩ k := by
  have hn4 : n % 4 = 1 := by decide
  unfold keyBit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_one]
  exact decide_eq_decide.mpr (by omega)

/-- **Negation-Invariant Bit `1` Has No Smooth-Algebra Escape (`1/2 + 2^-64` Rational Degree):**
Despite being negation-invariant, predicting bit `1` with `1/2 + 2^-64` correlation still forces
**`2 ^ 188 < max P.totalDegree Q.totalDegree`**. -/
theorem secp256k1_bit1_tiny_adv_rat_degree (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ (keyBit ⟨1, by decide⟩) k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 188 < max P.totalDegree Q.totalDegree :=
  secp256k1_all_bits_tiny_adv_rat_degree ⟨1, by decide⟩ P Q c₀ c₁ hc S hS_sub hS_match hadv

/-- **Negation-Invariant Bit `1` Division-Circuit Depth Floor (`1/2 + 2^-64` correlation):**
Despite escaping negation-based and depth-1 `TC⁰` obstructions, bit `1` still forces every
`RatArithCircuit` with division `/` gates to have **`189 ≤ C.depth`** at `1/2 + 2^-64` correlation! -/
theorem secp256k1_bit1_tiny_adv_rat_depth (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S,
      C.evalOpt (ptX k) (ptY k) = some (boolEnc c₀ c₁ (keyBit ⟨1, by decide⟩ k)))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    189 ≤ C.depth :=
  secp256k1_all_bits_tiny_adv_rat_depth ⟨1, by decide⟩ C c₀ c₁ hc S hS_sub hS_match hadv

/-- **Negation-Invariant Bit `1` Free-Addition `ArithCircuit.mulDepth` Floor (`1/2 + 2^-64`):**
Even with free `+`/`-` gates, `1/2 + 2^-64` correlation on bit `1` forces **`189 ≤ C.mulDepth`**! -/
theorem secp256k1_bit1_tiny_adv_poly_mulDepth (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.eval (ptX k) (ptY k) = boolEnc c₀ c₁ (keyBit ⟨1, by decide⟩ k))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    189 ≤ C.mulDepth :=
  secp256k1_all_bits_tiny_adv_poly_mulDepth ⟨1, by decide⟩ C c₀ c₁ hc S hS_sub hS_match hadv

/-- **Negation-Invariant Bit `1` Exact Division-Circuit Depth Floor (`253 ≤ C.depth`).** -/
theorem secp256k1_bit1_exact_rat_depth (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n →
      C.evalOpt (ptX k) (ptY k) = some (boolEnc c₀ c₁ (keyBit ⟨1, by decide⟩ k))) :
    253 ≤ C.depth :=
  secp256k1_all_bits_exact_rat_depth ⟨1, by decide⟩ C c₀ c₁ hc hC

/-- **Negation-Invariant Bit `1` Exact Free-Addition `ArithCircuit.mulDepth` Floor (`253 ≤ C.mulDepth`).** -/
theorem secp256k1_bit1_exact_poly_mulDepth (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n →
      C.eval (ptX k) (ptY k) = boolEnc c₀ c₁ (keyBit ⟨1, by decide⟩ k)) :
    253 ≤ C.mulDepth :=
  secp256k1_all_bits_exact_poly_mulDepth ⟨1, by decide⟩ C c₀ c₁ hc hC

/-! ## 6. Closing ALL `2^256 - 1` Goldreich–Levin Hard-Core Inner Products `⟨k, r⟩ mod 2` (`r ≠ 0`) -/

/-- **Master Goldreich–Levin Inner-Product Rational Advantage Bound on `secp256k1`:**
For EVERY nonzero 256-bit mask `r : Fin 256 → Bool` (`∃ i, r i = true` — all `2^256 - 1` masks,
ZERO exceptions!), EVERY two distinct field encodings `c₀ ≠ c₁ ∈ 𝔽_p`, EVERY rational function
`P / Q`, and EVERY subset `S ⊆ Icc 1 (n - 1)` of size `≥ (n - 1) / 2 + E` on which `P / Q` computes
`boolEnc c₀ c₁ (glBit r k)` without dividing by zero:
**`2 * E ≤ (2 ^ 256 - n + 1) + 24 * max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_gl_inner_prod_rat_advantage_bound (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (E : ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ (glBit r) k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    2 * E ≤ (2 ^ 256 - n + 1) + 24 * max P.totalDegree Q.totalDegree := by
  rcases hr with ⟨j, hrj⟩
  have hn_odd : n % 2 = 1 := by decide
  have hshift := two_pow_mem_range j
  set A := (bitShiftPairs j).filter fun k => k ∈ S ∧ k + 2 ^ j.val ∈ S
  have hpig : 2 * S.card ≤ (n - 1) + (2 ^ 256 - n + 1) + 2 * A.card :=
    bitShiftPairs_pigeonhole j S hS_sub
  have hA_sub : A ⊆ FlipSet S (glBit r) (2 ^ j.val) := by
    intro k hk
    simp only [A, bitShiftPairs, FlipSet, Finset.mem_filter] at hk ⊢
    rcases hk with ⟨⟨_, hk_false, _⟩, hkS, hksS⟩
    refine ⟨hkS, hksS, ?_⟩
    rw [glBit_shift_flips r j hrj hk_false]
    cases glBit r k <;> decide
  have hs_not : 2 ^ j.val ∉ A := fun h =>
    two_pow_notMem_bitShiftPairs j (Finset.mem_filter.mp h).1
  have hA_le := secp256k1_shift_flip_rat_bound_clean P Q c₀ c₁ hc (glBit r)
    hshift.1 hshift.2 S A hS_sub hS_match hA_sub hs_not
  omega

/-- **Master Goldreich–Levin Inner-Product Polynomial Advantage Bound on `secp256k1` (`Q = 1`):**
`2 * E ≤ (2 ^ 256 - n + 1) + 24 * P.totalDegree`. -/
theorem secp256k1_gl_inner_prod_poly_advantage_bound (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (E : ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesPredAt P c₀ c₁ (glBit r) k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    2 * E ≤ (2 ^ 256 - n + 1) + 24 * P.totalDegree := by
  have h := secp256k1_gl_inner_prod_rat_advantage_bound r hr P 1 c₀ c₁ hc S E hS_sub
    (fun k hk => ⟨by simp, by rw [map_one, div_one]; exact hS_match k hk⟩) hadv
  simp only [MvPolynomial.totalDegree_one] at h
  rwa [max_eq_left (Nat.zero_le _)] at h

/-! ### 6a. Tiny-Advantage (`1/2 + 2^-64`) Floors for ALL `2^256 - 1` Goldreich–Levin Masks -/

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Tiny-Advantage Rational Degree Floor:**
For EVERY nonzero mask `r : Fin 256 → Bool` (`∃ i, r i = true`) and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`,
achieving `1/2 + 2^-64` correlation (`(n - 1) / 2 + 2 ^ 191 ≤ S.card`) on
`innerProdMod2 (encodeNat 256 k) r` forces **`2 ^ 187 < max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_gl_inner_prod_tiny_adv_rat_degree (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesPredAt P Q c₀ c₁ (glBit r) k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 187 < max P.totalDegree Q.totalDegree := by
  have h := secp256k1_gl_inner_prod_rat_advantage_bound r hr P Q c₀ c₁ hc S (2 ^ 191)
    hS_sub hS_match hadv
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 24 hle) _) bound_gl_tiny)

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Tiny-Advantage Division-Circuit Depth Floor:**
For EVERY nonzero mask `r` (`∃ i, r i = true`) and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, every
`RatArithCircuit` **with division (`/`) gates** achieving `1/2 + 2^-64` correlation must have
**`188 ≤ C.depth`**! -/
theorem secp256k1_gl_inner_prod_tiny_adv_rat_depth (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true) (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.evalOpt (ptX k) (ptY k) = some (boolEnc c₀ c₁ (glBit r k)))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    188 ≤ C.depth := by
  have hrat : ∀ k ∈ S, RatMatchesPredAt C.toRat.1 C.toRat.2 c₀ c₁ (glBit r) k := fun k hk =>
    C.evalOpt_eq_div (ptX k) (ptY k) (boolEnc c₀ c₁ (glBit r k)) (hS_match k hk)
  have hgt := secp256k1_gl_inner_prod_tiny_adv_rat_degree r hr C.toRat.1 C.toRat.2 c₀ c₁ hc
    S hS_sub hrat hadv
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 187 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Tiny-Advantage Polynomial Degree Floor:**
For EVERY nonzero mask `r`, achieving `1/2 + 2^-64` correlation forces **`2 ^ 187 < P.totalDegree`**! -/
theorem secp256k1_gl_inner_prod_tiny_adv_poly_degree (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesPredAt P c₀ c₁ (glBit r) k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 187 < P.totalDegree := by
  have h := secp256k1_gl_inner_prod_poly_advantage_bound r hr P c₀ c₁ hc S (2 ^ 191)
    hS_sub hS_match hadv
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 24 hle) _) bound_gl_tiny)

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Tiny-Advantage `ArithCircuit.mulDepth` Floor:**
Even with FREE unbounded-depth `+` and `-` gates, for EVERY nonzero mask `r` (`∃ i, r i = true`),
`1/2 + 2^-64` correlation forces **`188 ≤ C.mulDepth`**! -/
theorem secp256k1_gl_inner_prod_tiny_adv_poly_mulDepth (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true) (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.eval (ptX k) (ptY k) = boolEnc c₀ c₁ (glBit r k))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    188 ≤ C.mulDepth := by
  have hpoly : ∀ k ∈ S, PolyMatchesPredAt C.toPoly c₀ c₁ (glBit r) k := fun k hk => by
    unfold PolyMatchesPredAt
    rw [← C.eval_eq_toPoly]
    exact hS_match k hk
  have hgt := secp256k1_gl_inner_prod_tiny_adv_poly_degree r hr C.toPoly c₀ c₁ hc S hS_sub
    hpoly hadv
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 187 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### 6b. Exact Floors for ALL `2^256 - 1` Goldreich–Levin Masks -/

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Exact Rational Degree Floor:**
For EVERY nonzero mask `r : Fin 256 → Bool` (`∃ i, r i = true`) and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`,
exact rational computation forces **`2 ^ 251 < max P.totalDegree Q.totalDegree`**! -/
theorem secp256k1_gl_inner_prod_exact_rat_degree (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesPredAt P Q c₀ c₁ (glBit r) k) :
    2 ^ 251 < max P.totalDegree Q.totalDegree := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  have h := secp256k1_gl_inner_prod_rat_advantage_bound r hr P Q c₀ c₁ hc (Finset.Icc 1 (n - 1))
    ((n - 1) / 2) (Finset.Subset.refl _)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact hPQ k hk.1 (by omega))
    (by rw [hcard]; omega)
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 24 hle) _) bound_gl_exact)

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Exact Division-Circuit Depth Floor:**
For EVERY nonzero mask `r` (`∃ i, r i = true`) and EVERY encoding `c₀ ≠ c₁ ∈ 𝔽_p`, every
`RatArithCircuit` **with division (`/`) gates** computing exact `glBit r` must have
**`252 ≤ C.depth`**! -/
theorem secp256k1_gl_inner_prod_exact_rat_depth (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true) (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n →
      C.evalOpt (ptX k) (ptY k) = some (boolEnc c₀ c₁ (glBit r k))) :
    252 ≤ C.depth := by
  have hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesPredAt C.toRat.1 C.toRat.2 c₀ c₁ (glBit r) k :=
    fun k hk1 hkn => C.evalOpt_eq_div (ptX k) (ptY k) (boolEnc c₀ c₁ (glBit r k)) (hC k hk1 hkn)
  have hgt := secp256k1_gl_inner_prod_exact_rat_degree r hr C.toRat.1 C.toRat.2 c₀ c₁ hc hPQ
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 251 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Exact Polynomial Degree Floor:**
For EVERY nonzero mask `r`, exact polynomial computation forces **`2 ^ 251 < P.totalDegree`**! -/
theorem secp256k1_gl_inner_prod_exact_poly_degree (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hP : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesPredAt P c₀ c₁ (glBit r) k) :
    2 ^ 251 < P.totalDegree := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  have h := secp256k1_gl_inner_prod_poly_advantage_bound r hr P c₀ c₁ hc (Finset.Icc 1 (n - 1))
    ((n - 1) / 2) (Finset.Subset.refl _)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact hP k hk.1 (by omega))
    (by rw [hcard]; omega)
  by_contra hle
  push Not at hle
  exact not_lt_of_ge h
    (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 24 hle) _) bound_gl_exact)

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Exact Free-Addition `ArithCircuit.mulDepth` Floor:**
Even with FREE unbounded-depth `+` and `-` gates, for EVERY nonzero mask `r` (`∃ i, r i = true`),
exact `ArithCircuit` computation forces **`252 ≤ C.mulDepth`**! -/
theorem secp256k1_gl_inner_prod_exact_poly_mulDepth (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true) (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.eval (ptX k) (ptY k) = boolEnc c₀ c₁ (glBit r k)) :
    252 ≤ C.mulDepth := by
  have hpoly : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesPredAt C.toPoly c₀ c₁ (glBit r) k :=
    fun k hk1 hkn => by
      unfold PolyMatchesPredAt
      rw [← C.eval_eq_toPoly]
      exact hC k hk1 hkn
  have hgt := secp256k1_gl_inner_prod_exact_poly_degree r hr C.toPoly c₀ c₁ hc hpoly
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 251 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end RhoFloor.InnerProdAlgFloor
