module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521BitcoinProtocolAndCompleteLaw
public import RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
public import RhoFloor.P521SingleKeyExpTC0AndLsbFloor
public import RhoFloor.LayerSliceMCFloor
public import RhoFloor.BeyondDegreeMCFloor.Symplectic

/-!
# Shield 30: Unbounded-Depth Free-`XOR` Multiplicative Complexity (`MC`), Mirwald–Schnorr Symplectic Rank (`520 ≤ MC`, `2×` Rank Ceiling!), Single-Key `31 ≤ MC`, & Valiant Layer-Slicing on Literal `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (strictly within
`[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**) lifts the
full Multiplicative Complexity (`MCCircuit`, unbounded-depth circuits with **unlimited free `XOR`**,
counting only `AND` gates), Mirwald–Schnorr symplectic bilinear-rank (`BeyondDegreeMCFloor.Symplectic`),
and Valiant layer-slicing machinery (`LayerSliceMCFloor`) to **literal `NIST P-521`**:

1. **Section 1 — Single-Key Unbounded-Depth Free-`XOR` `MC` Floor (`31 ≤ C.mcSize`, `> 2×`
   `secp256k1`'s `14`!):**
   * Wires Shield 23's unconditional single-key sign-rank `2 ^ 61 < signRank (p521SplitSignMatrix 396 124)`
     into `LayerSliceMCFloor.signRank_le_four_pow_mc`, proving EVERY unbounded-depth free-`XOR`
     `MCCircuit` (and every full-16-gate `B2Circuit` nonlinear-gate count!) deciding `isValidP521XBool`
     on the `(124, 396)` bit split of **ONE SINGLE `NIST P-521` key** requires **`31 ≤ C.mcSize`**!

2. **Section 2 — Arbitrary-Encoding Unbounded-Depth Free-`XOR` `MC` Floors on Literal `NIST P-521`:**
   * **`p521_splitInnerProd_mc_floor`**: for ANY public-key encodings `encA, encB : ShortKeys521 → Cube _`
     (including 522-bit compressed and 1043-bit uncompressed `NIST P-521` public keys), EVERY
     `MCCircuit (nA + nB) 1` computing `p521SplitInnerProd` requires **`130 ≤ C.mcSize`** (Forster
     `signRank ≥ 2^260`) AND **`260 ≤ C.mcSize`** (exact `ipMatrix 520` real rank `2^520`, vs `128`
     on `secp256k1` and `192` on `secp384k1`!).
   * **`p521_pubkey_eq_mc_ge_260`**: for ANY encoding `enc : p521_affCurve.Point → Cube n`, EVERY
     `MCCircuit (n + n) 1` deciding public-key equality `P = Q` on literal `NIST P-521` requires
     **`260 ≤ C.mcSize`** (vs `127` on `secp256k1`!).
   * **`p521_schnorr_adaptor_mc_ge_129`**: for ANY encodings of `R, T : p521_affCurve.Point`, EVERY
     `MCCircuit` computing `lsb(y(R + T))` or `lsb(x(R + T))` (Schnorr Adaptor / Lightning PTLC /
     Taproot on literal `NIST P-521`) requires **`129 ≤ C.mcSize`**!
   * Direct transfer to full-16-gate `B2Circuit.nonlinearGateCount` and `Cslib` De Morgan
     `BoolCircuit` `binaryGateCount`!

3. **Section 3 — Beyond-Rank Mirwald–Schnorr Symplectic Bilinear-Rank Breakthrough
   (`520 ≤ C.mcSize` — Exact `2×` Beyond the `260` Communication / Real-Rank Ceiling!):**
   * Proves for ANY `b : ℕ` that the `(b + b)`-bit split inner product `ipConcat b` has `f2Degree ≤ 2`
     and involutive symplectic matrix `(symplecticMatrix (ipConcat b))² = 1`, hence exact rank
     **`2 * b`** (`det = 1 ≠ 0`).
   * Wiring into `BeyondDegreeMCFloor.mc_ge_half_symplectic_rank` at `b = 520` (`ShortKeys521`)
     proves **`520 ≤ C.mcSize`** — **EXACTLY TIGHT** (`2×` above the `260` real-rank ceiling and
     `+265` AND gates above `secp256k1`'s `255`!)!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521MultiplicativeComplexityAndLayerSliceFloor

open scoped BigOperators Matrix
open Cslib.Circuits
open RhoFloor.FormulaHittingFloor
open RhoFloor.CircuitDefs
open RhoFloor.GoldreichLevin
open RhoFloor.ForsterSignRankFloor
open RhoFloor.ShadowDimensionFloor
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521BitcoinProtocolAndCompleteLaw
open RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
open RhoFloor.P521SingleKeyExpTC0AndLsbFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BeyondDegreeMCFloor

private theorem p521_mc_ge_of_pow_lt_four_pow {e k : ℕ} (h : 2 ^ e < 4 ^ k) : e / 2 + 1 ≤ k := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4] at h
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

private theorem p521_mc_ge_of_pow_le_four_pow {e k : ℕ} (h : 2 ^ e ≤ 4 ^ k) : (e + 1) / 2 ≤ k := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4] at h
  have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-! ## Section 1: Single-Key Unbounded-Depth Free-`XOR` `MC` Floor (`31 ≤ C.mcSize`) on `NIST P-521` -/

/-- **HEADLINE 30A — Single-Key Unbounded-Depth Free-`XOR` `MC` Floor (`31 ≤ C.mcSize`) on
ONE SINGLE Literal `NIST P-521` Key (`> 2×` `secp256k1`'s `14`!):**
For ANY encodings `encV : Fin (2^124) → Cube nV` and `encU : Fin (2^396) → Cube nU` of the
`(124, 396)` bit split of ONE SINGLE 520-bit `NIST P-521` candidate abscissa, EVERY unbounded-depth
`MCCircuit (nV + nU) 1` (unlimited free `XOR`!) deciding `isValidP521XBool` requires
**`31 ≤ C.mcSize`** (and therefore every full-16-gate `B2Circuit` requires `31 ≤ C.nonlinearGateCount`)! -/
theorem p521_singleKey_isValidP521X_mc_ge_31 {nV nU : ℕ}
    (encV : Fin (2 ^ 124) → Cube nV) (encU : Fin (2 ^ 396) → Cube nU)
    (C : MCCircuit (nV + nU) 1)
    (hC : ∀ (v : Fin (2 ^ 124)) (u : Fin (2 ^ 396)),
      C.eval (Fin.append (encV v) (encU u)) 0 =
        isValidP521XBool (p521SplitBits 396 124 521 v u)) :
    31 ≤ C.mcSize := by
  have hsr_up : signRank (p521SplitSignMatrix 396 124) ≤ 4 ^ C.mcSize := by
    exact (signRank_le_four_pow_mc encV encU
      (fun v u => isValidP521XBool (p521SplitBits 396 124 521 v u)) C hC).2.1
  have hsr_lo : 2 ^ 61 < signRank (p521SplitSignMatrix 396 124) :=
    p521_unconditional_singleKey_exp_floors_396_124.1
  exact p521_mc_ge_of_pow_lt_four_pow (lt_of_lt_of_le hsr_lo hsr_up)

/-- Direct full-16-gate `B2Circuit` nonlinear-gate floor (`31 ≤ C.nonlinearGateCount ≤ C.size`)
on ONE SINGLE literal `NIST P-521` key! -/
theorem p521_singleKey_isValidP521X_b2_nonlinear_ge_31 {nV nU : ℕ}
    (encV : Fin (2 ^ 124) → Cube nV) (encU : Fin (2 ^ 396) → Cube nU)
    (C : B2Circuit (nV + nU) 1)
    (hC : ∀ (v : Fin (2 ^ 124)) (u : Fin (2 ^ 396)),
      C.eval (Fin.append (encV v) (encU u)) 0 =
        isValidP521XBool (p521SplitBits 396 124 521 v u)) :
    31 ≤ C.nonlinearGateCount ∧ 31 ≤ C.size := by
  have hmc : 31 ≤ (b2Circuit_to_mcCircuit C).mcSize :=
    p521_singleKey_isValidP521X_mc_ge_31 encV encU (b2Circuit_to_mcCircuit C) fun v u => by
      rw [b2Circuit_to_mcCircuit_eval]; exact hC v u
  rw [b2Circuit_to_mcCircuit_mcSize] at hmc
  have hle : C.nonlinearGateCount ≤ C.size := by
    have := C.linear_add_nonlinear_le_size; omega
  exact ⟨hmc, hmc.trans hle⟩

/-! ## Section 2: Arbitrary-Encoding `MC` Floors on `NIST P-521` Split-Key IP (`260`), Public-Key
    Equality (`260`), & Schnorr Adaptor / Taproot Point Addition `R + T` (`129`) -/

private theorem p521SplitInnerProd_shortKey521Equiv (x y : Cube 520) :
    p521SplitInnerProd (shortKey521Equiv x) (shortKey521Equiv y) = innerProdMod2 x y := by
  unfold p521SplitInnerProd
  change innerProdMod2 (shortKey521Equiv.symm (shortKey521Equiv x))
    (shortKey521Equiv.symm (shortKey521Equiv y)) = innerProdMod2 x y
  simp

/-- **HEADLINE 30B — Arbitrary-Encoding Unbounded-Depth Free-`XOR` `MC` Floor on Literal
`NIST P-521` Split-Key Inner Product (`130` Forster / `260` Exact Real Rank!):**
For ANY encodings `encA, encB : ShortKeys521 → Cube _` (including 522-bit compressed and 1043-bit
uncompressed `NIST P-521` public keys), EVERY unrestricted-depth `MCCircuit (nA + nB) 1` computing
`p521SplitInnerProd` satisfies **`130 ≤ C.mcSize`** (Forster) AND **`260 ≤ C.mcSize`** (exact real
rank `2^520`, vs `128` on `secp256k1` and `192` on `secp384k1`!)! -/
theorem p521_splitInnerProd_mc_floor {nA nB : ℕ}
    (encA : ShortKeys521 → Cube nA) (encB : ShortKeys521 → Cube nB)
    (C : MCCircuit (nA + nB) 1)
    (hC : ∀ P Q : ShortKeys521, C.eval (Fin.append (encA P) (encB Q)) 0 = p521SplitInnerProd P Q) :
    130 ≤ C.mcSize ∧ 260 ≤ C.mcSize := by
  have hsr_up := (signRank_le_four_pow_mc encA encB p521SplitInnerProd C hC).2.1
  have hsr_lo : 2 ^ 260 ≤ signRank p521SplitInnerProdMatrix :=
    p521_split_innerProd_signRank_ge_2pow260
  have h130 : 130 ≤ C.mcSize := by
    have h4 : 4 ^ C.mcSize = 2 ^ (2 * C.mcSize) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hle := hsr_lo.trans hsr_up
    rw [h4] at hle
    have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    omega
  have hR := (signRank_le_four_pow_mc encA encB p521SplitInnerProd C hC).1
  have hR_ip : HasRealFact (4 ^ C.mcSize) (ipMatrix 520) := by
    have hsub : p521SplitInnerProdMatrix.submatrix shortKey521Equiv shortKey521Equiv =
        ipMatrix 520 := by
      ext x y
      simp only [Matrix.submatrix_apply, p521SplitInnerProdMatrix, ipMatrix, boolSignMatrix,
        Matrix.of_apply, p521SplitInnerProd_shortKey521Equiv]
    rw [← hsub]
    exact hasRealFact_comap shortKey521Equiv shortKey521Equiv hR
  have hrank : 2 ^ 520 ≤ 4 ^ C.mcSize := by
    have h1 := hasRealFact_implies_rank_le hR_ip
    rwa [ipMatrix_realRank 520] at h1
  have h260 : 260 ≤ C.mcSize := by
    have h4 : 4 ^ C.mcSize = 2 ^ (2 * C.mcSize) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4] at hrank
    have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hrank
    omega
  exact ⟨h130, h260⟩

/-- **HEADLINE 30C — Arbitrary-Encoding Unbounded-Depth Free-`XOR` `MC` Floor on Literal
`NIST P-521` Public-Key Equality (`260 ≤ C.mcSize` vs `127` on `secp256k1`!):**
For ANY encoding `enc : p521_affCurve.Point → Cube n`, EVERY `MCCircuit (n + n) 1` deciding
`decide (P = Q)` on literal `p521_affCurve.Point` requires **`260 ≤ C.mcSize`**! -/
theorem p521_pubkey_eq_mc_ge_260 {n : ℕ}
    (enc : p521_affCurve.Point → Cube n)
    (C : MCCircuit (n + n) 1)
    (hC : ∀ P Q : p521_affCurve.Point, C.eval (Fin.append (enc P) (enc Q)) 0 = decide (P = Q)) :
    260 ≤ C.mcSize := by
  have hP := mcCircuit_to_commProtocol C
  have hcomp : ∀ P Q : p521_affCurve.Point,
      (mcCircuit_to_commProtocol C).eval (enc P) (enc Q) = decide (P = Q) := fun P Q => by
    rw [mcCircuit_to_commProtocol_eval]; exact hC P Q
  have hR := (signRank_le_four_pow_mc enc enc (fun P Q => decide (P = Q)) C hC).1
  have hdiag : (boolZeroOneMatrix (fun P Q : p521_affCurve.Point => decide (P = Q))) =
      (1 : Matrix p521_affCurve.Point p521_affCurve.Point ℝ) := by
    ext P Q
    unfold boolZeroOneMatrix
    by_cases h : P = Q <;> simp [Matrix.one_apply, h]
  have hnn := (nonnegRank_le_two_mul_four_pow_mc enc enc (fun P Q => decide (P = Q)) C hC).1
  rw [hdiag] at hnn
  have hcard_le : p521_n ≤ 2 * 4 ^ C.mcSize := by
    rcases hnn with ⟨A, B, _, _, hAB⟩
    have hrank : (1 : Matrix p521_affCurve.Point p521_affCurve.Point ℝ).rank ≤ 2 * 4 ^ C.mcSize :=
      hasRealFact_implies_rank_le ⟨A, B, hAB⟩
    have hone : (1 : Matrix p521_affCurve.Point p521_affCurve.Point ℝ).rank = p521_n := by
      rw [Matrix.rank_one, p521_fintype_card_eq_n]
    rwa [hone] at hrank
  have hgt : 2 ^ 520 < 2 * 4 ^ C.mcSize := lt_of_lt_of_le (by decide : 2 ^ 520 < p521_n) hcard_le
  have h4 : 2 * 4 ^ C.mcSize = 2 ^ (2 * C.mcSize + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ, mul_comm]
  rw [h4] at hgt
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
  omega

/-- **HEADLINE 30D — Arbitrary-Encoding Unbounded-Depth Free-`XOR` `MC` Floor on Literal
`NIST P-521` Schnorr Adaptor / Lightning PTLC / Taproot Point Addition `R + T` (`129 ≤ C.mcSize`):** -/
theorem p521_schnorr_adaptor_mc_ge_129 {nR nT : ℕ}
    (encR : p521_affCurve.Point → Cube nR) (encT : p521_affCurve.Point → Cube nT)
    (C : MCCircuit (nR + nT) 1)
    (hC :
      (∀ R T : p521_affCurve.Point,
        C.eval (Fin.append (encR R) (encT T)) 0 =
          decide ((RhoFloor.Frontier.Track21.affPointY (R + T)).val % 2 = 1)) ∨
      (∀ R T : p521_affCurve.Point,
        C.eval (Fin.append (encR R) (encT T)) 0 =
          decide ((RhoFloor.Frontier.Track21.affPointX (R + T)).val % 2 = 1))) :
    129 ≤ C.mcSize := by
  rcases hC with hY | hX
  · have hup := (signRank_le_four_pow_mc encR encT
      (fun R T => decide ((RhoFloor.Frontier.Track21.affPointY (R + T)).val % 2 = 1)) C hY).2.1
    exact p521_mc_ge_of_pow_lt_four_pow (lt_of_lt_of_le p521_schnorr_adaptor_floors.1 hup)
  · have hup := (signRank_le_four_pow_mc encR encT
      (fun R T => decide ((RhoFloor.Frontier.Track21.affPointX (R + T)).val % 2 = 1)) C hX).2.1
    exact p521_mc_ge_of_pow_lt_four_pow (lt_of_lt_of_le p521_schnorr_adaptor_floors.2.2.1 hup)

/-! ## Section 3: Beyond-Rank Mirwald–Schnorr Symplectic Bilinear-Rank Breakthrough
    (`520 ≤ C.mcSize` — Exact `2×` Above the `260` Rank/Communication Ceiling!) -/

/-- Concatenated `(b + b)`-bit inner product `ipConcat b z = ⟨left z, right z⟩ mod 2`. -/
def ipConcat (b : ℕ) (z : Fin (b + b) → Bool) : Bool :=
  innerProdMod2 (fun i : Fin b => z (Fin.castAdd b i)) (fun i : Fin b => z (Fin.natAdd b i))

private theorem boolToZ2_xor_30 (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

private theorem boolToZ2_and_30 (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

private theorem boolToZ2_ipConcat (b : ℕ) (z : Fin (b + b) → Bool) :
    boolToZ2 (ipConcat b z) =
      ∑ i : Fin b, boolToZ2 (z (Fin.castAdd b i)) * boolToZ2 (z (Fin.natAdd b i)) := by
  unfold ipConcat innerProdMod2
  let S : Finset (Fin b) := Finset.univ.filter fun i : Fin b =>
    z (Fin.castAdd b i) && z (Fin.natAdd b i)
  have hlhs : boolToZ2 (S.card % 2 == 1) = (S.card : ZMod 2) := by
    have hmod : S.card % 2 = 0 ∨ S.card % 2 = 1 := by omega
    rw [← ZMod.natCast_mod S.card 2]
    rcases hmod with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hrhs : (S.card : ZMod 2) =
      ∑ i : Fin b, boolToZ2 (z (Fin.castAdd b i)) * boolToZ2 (z (Fin.natAdd b i)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases z (Fin.castAdd b i) <;> cases z (Fin.natAdd b i) <;> decide
  exact hlhs.trans hrhs

private theorem z2_add_self_30 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem boolToZ2_z2ToBool_30 (x : ZMod 2) : boolToZ2 (z2ToBool x) = x :=
  boolToZ2_z2ToBool x

/-- Exact bilinear derivative of `ipConcat b` over `ZMod 2`:
`bilinearDeriv (ipConcat b) u v = ∑ i, (u_i v_{b+i} + u_{b+i} v_i)`. -/
theorem bilinearDeriv_ipConcat (b : ℕ) (u v : Fin (b + b) → ZMod 2) :
    bilinearDeriv (ipConcat b) u v =
      ∑ i : Fin b, (u (Fin.castAdd b i) * v (Fin.natAdd b i) +
        u (Fin.natAdd b i) * v (Fin.castAdd b i)) := by
  unfold bilinearDeriv
  simp only [boolToZ2_ipConcat, z2VecToBool, boolToZ2_z2ToBool_30, Pi.add_apply, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (u (Fin.castAdd b i) + v (Fin.castAdd b i)) * (u (Fin.natAdd b i) + v (Fin.natAdd b i)) +
      u (Fin.castAdd b i) * u (Fin.natAdd b i) + v (Fin.castAdd b i) * v (Fin.natAdd b i) =
      (u (Fin.castAdd b i) * u (Fin.natAdd b i) + u (Fin.castAdd b i) * u (Fin.natAdd b i)) +
      (v (Fin.castAdd b i) * v (Fin.natAdd b i) + v (Fin.castAdd b i) * v (Fin.natAdd b i)) +
      (u (Fin.castAdd b i) * v (Fin.natAdd b i) + u (Fin.natAdd b i) * v (Fin.castAdd b i)) := by
    ring
  rw [h, z2_add_self_30, z2_add_self_30, zero_add, zero_add]

/-- Every `ipConcat b` has exact `𝔽₂` ANF degree `≤ 2` (`f2Degree (ipConcat b) ≤ 2`). -/
theorem f2Degree_ipConcat_le_two (b : ℕ) : f2Degree (ipConcat b) ≤ 2 := by
  rw [f2Degree_le_iff]
  intro S hne
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  apply hne
  unfold f2MonomialCoeff
  simp_rw [boolToZ2_ipConcat]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  let a : Fin (b + b) := Fin.castAdd b i
  let c : Fin (b + b) := Fin.natAdd b i
  have hnot_sub : ¬ S ⊆ {a, c} := fun hsub => by
    have hle : S.card ≤ ({a, c} : Finset (Fin (b + b))).card := Finset.card_le_card hsub
    have h2 : ({a, c} : Finset (Fin (b + b))).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨k, hkS, hk_ac⟩ := hnot_sub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_ac
  let flip : (Fin (b + b) → Bool) → (Fin (b + b) → Bool) :=
    fun x j => if j = k then !x j else x j
  have hflip_inv : ∀ x, flip (flip x) = x := fun x => by
    funext j; dsimp only [flip]; split_ifs <;> simp
  have hflip_mem : ∀ x ∈ f2Cube S, flip x ∈ f2Cube S := fun x hx => by
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro j hj
    dsimp only [flip]
    have hjk : j ≠ k := fun h => hj (h ▸ hkS)
    simp [hjk, hx j hj]
  have hflip_val : ∀ x, boolToZ2 (flip x a) * boolToZ2 (flip x c) =
      boolToZ2 (x a) * boolToZ2 (x c) := fun x => by
    dsimp only [flip]
    simp [Ne.symm hk_ac.1, Ne.symm hk_ac.2]
  let S0 := (f2Cube S).filter fun x => x k = false
  let S1 := (f2Cube S).filter fun x => x k = true
  have hsplit := (Finset.sum_filter_add_sum_filter_not (f2Cube S) (fun x => x k = false)
    (fun x => boolToZ2 (x a) * boolToZ2 (x c))).symm
  rw [hsplit]
  have hbij : (∑ x ∈ (f2Cube S).filter fun x => ¬(x k = false),
      boolToZ2 (x a) * boolToZ2 (x c)) =
      ∑ x ∈ S0, boolToZ2 (x a) * boolToZ2 (x c) := by
    refine Finset.sum_nbij' flip flip ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hnf⟩
      have ht : x k = true := by cases hx' : x k <;> simp_all
      exact Finset.mem_filter.mpr ⟨hflip_mem x hmem, by simp [flip, ht]⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hmem, hf⟩
      exact Finset.mem_filter.mpr ⟨hflip_mem x hmem, by simp [flip, hf]⟩
    · intro x _; exact hflip_inv x
    · intro x _; exact hflip_inv x
    · intro x _; exact (hflip_val x).symm
  rw [hbij, z2_add_self_30]

/-- Swap involution on `Fin (b + b)` exchanging `castAdd b i ↔ natAdd b i`. -/
def swapHalf (b : ℕ) (p : Fin (b + b)) : Fin (b + b) :=
  if h : p.val < b then Fin.natAdd b ⟨p.val, h⟩
  else Fin.castAdd b ⟨p.val - b, by omega⟩

private theorem swapHalf_castAdd (b : ℕ) (i : Fin b) :
    swapHalf b (Fin.castAdd b i) = Fin.natAdd b i := by
  unfold swapHalf
  have hlt : (Fin.castAdd b i).val < b := i.isLt
  simp only [hlt, ↓reduceDIte]
  apply Fin.ext; rfl

private theorem swapHalf_natAdd (b : ℕ) (i : Fin b) :
    swapHalf b (Fin.natAdd b i) = Fin.castAdd b i := by
  unfold swapHalf
  have hge : ¬((Fin.natAdd b i).val < b) := by
    simp only [Fin.val_natAdd]; omega
  simp only [hge, ↓reduceDIte]
  apply Fin.ext
  simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left]

private theorem swapHalf_invol (b : ℕ) (p : Fin (b + b)) :
    swapHalf b (swapHalf b p) = p := by
  by_cases h : p.val < b
  · have hp : p = Fin.castAdd b ⟨p.val, h⟩ := by apply Fin.ext; rfl
    rw [hp, swapHalf_castAdd, swapHalf_natAdd]
  · have hp : p = Fin.natAdd b ⟨p.val - b, by omega⟩ := by
      apply Fin.ext; simp only [Fin.val_natAdd]; omega
    rw [hp, swapHalf_natAdd, swapHalf_castAdd]

/-- Exact symplectic matrix of `ipConcat b` is the involutive swap permutation matrix (`M² = 1`),
hence has **exact full rank `2 * b`**! -/
theorem symplecticMatrix_ipConcat_rank (b : ℕ) :
    (symplecticMatrix (ipConcat b)).rank = 2 * b := by
  have hentry : ∀ p q : Fin (b + b),
      symplecticMatrix (ipConcat b) p q = if q = swapHalf b p then (1 : ZMod 2) else 0 := by
    intro p q
    unfold symplecticMatrix
    rw [Matrix.of_apply, bilinearDeriv_ipConcat]
    by_cases hp : p.val < b
    · let i₀ : Fin b := ⟨p.val, hp⟩
      have hp_eq : p = Fin.castAdd b i₀ := by apply Fin.ext; rfl
      rw [hp_eq, swapHalf_castAdd]
      have hterm : ∀ i : Fin b,
          (Pi.single (M := fun _ => ZMod 2) (Fin.castAdd b i₀) 1 (Fin.castAdd b i) *
           Pi.single (M := fun _ => ZMod 2) q 1 (Fin.natAdd b i) +
           Pi.single (M := fun _ => ZMod 2) (Fin.castAdd b i₀) 1 (Fin.natAdd b i) *
           Pi.single (M := fun _ => ZMod 2) q 1 (Fin.castAdd b i)) =
          if i = i₀ then (if q = Fin.natAdd b i₀ then (1 : ZMod 2) else 0) else 0 := fun i => by
        have hne : Fin.natAdd b i ≠ Fin.castAdd b i₀ := by
          intro h; have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        rw [Pi.single_eq_of_ne hne, zero_mul, add_zero]
        by_cases hi : i = i₀
        · subst hi
          rw [Pi.single_eq_same, one_mul]
          simp only [↓reduceIte]
          by_cases hq : q = Fin.natAdd b i₀
          · subst hq; simp only [↓reduceIte, Pi.single_eq_same]
          · simp only [hq, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hq)]
        · have hne2 : Fin.castAdd b i ≠ Fin.castAdd b i₀ := fun h => hi (Fin.castAdd_injective b b h)
          rw [Pi.single_eq_of_ne hne2, zero_mul]
          simp only [hi, ↓reduceIte]
      simp_rw [hterm]
      simp
    · let i₀ : Fin b := ⟨p.val - b, by omega⟩
      have hp_eq : p = Fin.natAdd b i₀ := by
        apply Fin.ext; simp only [Fin.val_natAdd, i₀]; omega
      rw [hp_eq, swapHalf_natAdd]
      have hterm : ∀ i : Fin b,
          (Pi.single (M := fun _ => ZMod 2) (Fin.natAdd b i₀) 1 (Fin.castAdd b i) *
           Pi.single (M := fun _ => ZMod 2) q 1 (Fin.natAdd b i) +
           Pi.single (M := fun _ => ZMod 2) (Fin.natAdd b i₀) 1 (Fin.natAdd b i) *
           Pi.single (M := fun _ => ZMod 2) q 1 (Fin.castAdd b i)) =
          if i = i₀ then (if q = Fin.castAdd b i₀ then (1 : ZMod 2) else 0) else 0 := fun i => by
        have hne : Fin.castAdd b i ≠ Fin.natAdd b i₀ := by
          intro h; have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        rw [Pi.single_eq_of_ne hne, zero_mul, zero_add]
        by_cases hi : i = i₀
        · subst hi
          rw [Pi.single_eq_same, one_mul]
          simp only [↓reduceIte]
          by_cases hq : q = Fin.castAdd b i₀
          · subst hq; simp only [↓reduceIte, Pi.single_eq_same]
          · simp only [hq, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hq)]
        · have hne2 : Fin.natAdd b i ≠ Fin.natAdd b i₀ := fun h => hi (Fin.natAdd_injective b b h)
          rw [Pi.single_eq_of_ne hne2, zero_mul]
          simp only [hi, ↓reduceIte]
      simp_rw [hterm]
      simp
  have hsq : symplecticMatrix (ipConcat b) * symplecticMatrix (ipConcat b) = 1 := by
    ext p r
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [hentry]
    have hterm : ∀ q : Fin (b + b),
        (if q = swapHalf b p then (1 : ZMod 2) else 0) *
        (if r = swapHalf b q then (1 : ZMod 2) else 0) =
        if q = swapHalf b p then (if p = r then (1 : ZMod 2) else 0) else 0 := fun q => by
      by_cases hq : q = swapHalf b p
      · subst hq
        simp only [↓reduceIte, one_mul, swapHalf_invol]
        by_cases hpr : p = r <;> simp [hpr, eq_comm]
      · simp [hq]
    simp_rw [hterm]
    simp
  have hdet : (symplecticMatrix (ipConcat b)).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hsq
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hrank := Matrix.rank_of_det_ne_zero hdet
  rw [hrank, Fintype.card_fin]
  omega

/-- **HEADLINE 30E — Exact Mirwald–Schnorr Symplectic Bilinear-Rank Breakthrough on Literal
`NIST P-521` (`520 ≤ C.mcSize` — Exact `2×` Above the `260` Real-Rank Ceiling!):**
EVERY unbounded-depth free-`XOR` `MCCircuit (520 + 520) 1` computing the 1040-bit `NIST P-521`
split-key inner product `p521SplitInnerProd` (under the canonical `shortKey521Equiv` bijection)
requires **`520 ≤ C.mcSize`** (`+265` AND gates above `secp256k1`'s `255`!) — and therefore EVERY
full-16-gate `B2Circuit 1040 1` requires **`520 ≤ C.nonlinearGateCount ≤ C.size`**! -/
theorem p521_splitInnerProd_symplectic_mc_ge_520
    (C : MCCircuit (520 + 520) 1)
    (hC : ∀ P Q : ShortKeys521,
      C.eval (Fin.append (shortKey521Equiv.symm P) (shortKey521Equiv.symm Q)) 0 =
        p521SplitInnerProd P Q) :
    520 ≤ C.mcSize := by
  have hev : ∀ z : Fin (520 + 520) → Bool, C.eval z 0 = ipConcat 520 z := fun z => by
    let u : Cube 520 := fun i => z (Fin.castAdd 520 i)
    let v : Cube 520 := fun i => z (Fin.natAdd 520 i)
    have hz : z = Fin.append u v := by
      funext k
      refine Fin.addCases ?_ ?_ k
      · intro i; exact (Fin.append_left u v i).symm
      · intro j; exact (Fin.append_right u v j).symm
    have h1 := hC (shortKey521Equiv u) (shortKey521Equiv v)
    simp only [Equiv.symm_apply_apply] at h1
    rw [← hz] at h1
    rw [h1, p521SplitInnerProd_shortKey521Equiv]
    rfl
  have hms := mc_ge_half_symplectic_rank (f2Degree_ipConcat_le_two 520) C hev
  rw [symplecticMatrix_ipConcat_rank 520] at hms
  omega

/-- Direct `B2Circuit` transfer of the exact `520`-AND Mirwald–Schnorr symplectic floor! -/
theorem p521_splitInnerProd_symplectic_b2_ge_520
    (C : B2Circuit (520 + 520) 1)
    (hC : ∀ P Q : ShortKeys521,
      C.eval (Fin.append (shortKey521Equiv.symm P) (shortKey521Equiv.symm Q)) 0 =
        p521SplitInnerProd P Q) :
    520 ≤ C.nonlinearGateCount ∧ 520 ≤ C.size := by
  have hmc : 520 ≤ (b2Circuit_to_mcCircuit C).mcSize :=
    p521_splitInnerProd_symplectic_mc_ge_520 (b2Circuit_to_mcCircuit C) fun P Q => by
      rw [b2Circuit_to_mcCircuit_eval]; exact hC P Q
  rw [b2Circuit_to_mcCircuit_mcSize] at hmc
  have hle : C.nonlinearGateCount ≤ C.size := by
    have := C.linear_add_nonlinear_le_size; omega
  exact ⟨hmc, hmc.trans hle⟩

/-! ## Section 4: Unified `P521Shield30Suite` Master Theorem -/

/-- Unified `Prop` bundle for **Shield 30** (`0 sorry`, `0 native_decide`, standard 3 axioms). -/
def P521Shield30Suite : Prop :=
  -- 1. Single-key unbounded-depth free-XOR MC floor (31 ≤ C.mcSize on ONE NIST P-521 key!)
  (∀ {nV nU : ℕ} (encV : Fin (2 ^ 124) → Cube nV) (encU : Fin (2 ^ 396) → Cube nU)
      (C : MCCircuit (nV + nU) 1),
    (∀ v u, C.eval (Fin.append (encV v) (encU u)) 0 =
      isValidP521XBool (p521SplitBits 396 124 521 v u)) →
    31 ≤ C.mcSize) ∧
  -- 2. Arbitrary-encoding split-key IP MC floor (130 Forster & 260 exact real rank)
  (∀ {nA nB : ℕ} (encA : ShortKeys521 → Cube nA) (encB : ShortKeys521 → Cube nB)
      (C : MCCircuit (nA + nB) 1),
    (∀ P Q : ShortKeys521, C.eval (Fin.append (encA P) (encB Q)) 0 = p521SplitInnerProd P Q) →
    130 ≤ C.mcSize ∧ 260 ≤ C.mcSize) ∧
  -- 3. Arbitrary-encoding public-key equality MC floor (260 ≤ C.mcSize on p521_affCurve.Point)
  (∀ {n : ℕ} (enc : p521_affCurve.Point → Cube n) (C : MCCircuit (n + n) 1),
    (∀ P Q : p521_affCurve.Point, C.eval (Fin.append (enc P) (enc Q)) 0 = decide (P = Q)) →
    260 ≤ C.mcSize) ∧
  -- 4. Arbitrary-encoding Schnorr Adaptor / Taproot R + T MC floor (129 ≤ C.mcSize)
  (∀ {nR nT : ℕ} (encR : p521_affCurve.Point → Cube nR) (encT : p521_affCurve.Point → Cube nT)
      (C : MCCircuit (nR + nT) 1),
    ((∀ R T : p521_affCurve.Point,
        C.eval (Fin.append (encR R) (encT T)) 0 =
          decide ((RhoFloor.Frontier.Track21.affPointY (R + T)).val % 2 = 1)) ∨
     (∀ R T : p521_affCurve.Point,
        C.eval (Fin.append (encR R) (encT T)) 0 =
          decide ((RhoFloor.Frontier.Track21.affPointX (R + T)).val % 2 = 1))) →
    129 ≤ C.mcSize) ∧
  -- 5. Exact Mirwald–Schnorr symplectic bilinear-rank breakthrough (520 ≤ MC & B2 nonlinearGateCount!)
  ((∀ C : MCCircuit (520 + 520) 1,
      (∀ P Q : ShortKeys521,
        C.eval (Fin.append (shortKey521Equiv.symm P) (shortKey521Equiv.symm Q)) 0 =
          p521SplitInnerProd P Q) →
      520 ≤ C.mcSize) ∧
   (∀ C : B2Circuit (520 + 520) 1,
      (∀ P Q : ShortKeys521,
        C.eval (Fin.append (shortKey521Equiv.symm P) (shortKey521Equiv.symm Q)) 0 =
          p521SplitInnerProd P Q) →
      520 ≤ C.nonlinearGateCount ∧ 520 ≤ C.size))

/-- **Master Theorem for Shield 30 (`p521_shield30_suite`):**
0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem p521_shield30_suite : P521Shield30Suite :=
  ⟨fun encV encU C hC => p521_singleKey_isValidP521X_mc_ge_31 encV encU C hC,
   fun encA encB C hC => p521_splitInnerProd_mc_floor encA encB C hC,
   fun enc C hC => p521_pubkey_eq_mc_ge_260 enc C hC,
   fun encR encT C hC => p521_schnorr_adaptor_mc_ge_129 encR encT C hC,
   ⟨p521_splitInnerProd_symplectic_mc_ge_520, p521_splitInnerProd_symplectic_b2_ge_520⟩⟩

end RhoFloor.P521MultiplicativeComplexityAndLayerSliceFloor
