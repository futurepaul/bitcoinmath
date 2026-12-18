module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521SchnorrAGMForkingSecurity
public import RhoFloor.P521ProtocolFrostBIP340AndHNPFloor
public import RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
public import RhoFloor.P521QuantumQueryAndProofComplexityFloor
public import RhoFloor.BranchingProgramFloor
public import RhoFloor.PebblingSpaceTimeFloor
public import RhoFloor.StreamingSketchFloor
public import RhoFloor.LayerSliceMCFloor
public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.CommunicationFloor
public import RhoFloor.GoldreichLevin

/-!
# Literal `NIST P-521` Branching-Program, OBDD, `p`-Pass Streaming, Quadratic Time-Space, Adaptive Cell-Probe, & Entangled Quantum-Communication Lower Bounds

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
lifts the full space-time, branching-program, streaming, cell-probe, and quantum-communication
lower-bound suite to **literal `NIST P-521`** (`p521_n > 2^520`, cofactor `1`), achieving
**`+66` to `+279` bits** stronger bounds than `secp256k1`:

1. **Injective 523-Bit SEC1-Style Compressed `NIST P-521` Encoding (`p521EncodeCompressed`):**
   Bit `0` = affine flag, bits `1..521` = little-endian `x`-coordinate, bit `522` = `y` parity.
2. **Nečiporuk General Branching Program & OBDD Floors on `NIST P-521` (`m ≤ 2^260`, `+140` bits range over `secp256k1`):**
   * `p521_batch_distinct_bp_log`: `m * ((m - 1) * 260) ≤ (2 * P.size + m) * Nat.clog 2 (P.size + 2)`.
   * `p521_batch_distinct_bp_quadratic`: **`m * m ≤ 8 * P.size`** for all `2 ≤ m ≤ 2^260`.
   * `p521_split_equality_obdd`: **`p521_n ≤ O.size`** (`> 2^520`, `+265` bits over `secp256k1`).
3. **1-Pass & `p`-Pass Streaming / Sketch Space Floors on `NIST P-521`:**
   * `p521_stream_duplicate_exact_space_ge` (`m ≤ S`) & `p521_stream_duplicate_rand_space_ge`
     (`3 * m ≤ 8 * (S + 1) ∧ m / 4 ≤ S`) for `m ≤ 2^519` (`+279` bits range over `secp256k1`).
   * `p521_split_key_eq_pPass_streaming_ge`: **`521 ≤ (2 * p - 1) * S`** (`+265` bits over `secp256k1`).
   * `p521_split_key_inner_prod_pPass_streaming_ge` & `…_rand_…`: `128 ≤ (2p-1)S` at `1/2 + 2^-128`,
     `259 ≤ (2p-1)S` at `3/4`, and **`520 ≤ (2p-1)S`** exact!
4. **Quadratic `MultiOutputBP` Time-Space Tradeoff on Compressed `NIST P-521` Cauchy Multi-Scalar Multiplication:**
   * `p521_cauchy_time_width`: `p521_n ^ r ≤ q * W`.
   * `p521_compressed_cauchy_time_space`: **`m * m * 520 ≤ 6 * T * (S + (T + 1).log2 + 1)`** for
     `2 ≤ m ≤ 2^260` (`+265` bits/coeff and `+140` bits range over `secp256k1`!).
5. **Adaptive Static Cell-Probe Data-Structure Wall on Literal `NIST P-521`:**
   * `p521_cellProbe_floor`: **`2 ^ 520 ≤ (S * 2 ^ w) ^ t`** (and `520 ≤ t * (Nat.clog 2 S + w)`).
6. **Entanglement-Assisted Quantum Communication Lower Bound (`γ₂` Norm) on Literal `NIST P-521`:**
   * `p521_entangled_quantum_comm_floor`: **`130 ≤ q`** qubits (`+66` qubits over `secp256k1`!).

**Honest scope note:** All theorems here hold unconditionally in their stated computational models
(general branching programs, OBDDs, `p`-pass streaming, multi-output branching programs, adaptive
cell-probe data structures, and two-party quantum communication), and do not prove superpolynomial
lower bounds for unrestricted single-key Boolean circuits (`P ≠ NP`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521SpaceTimeStreamingCellProbeFloor

open scoped BigOperators Matrix
open RhoFloor.CircuitDefs
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521ProtocolFrostBIP340AndHNPFloor
open RhoFloor.P521CircuitAC0TC0PTFAndGateElimFloor
open RhoFloor.P521QuantumQueryAndProofComplexityFloor
open RhoFloor.FormulaHittingFloor
open RhoFloor.BranchingProgramFloor
open RhoFloor.PebblingSpaceTimeFloor
open RhoFloor.StreamingSketchFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.CommunicationFloor
open RhoFloor.GoldreichLevin

/-! ## Section 1: Injective 523-Bit Compressed `NIST P-521` Point Encoding -/

private theorem p521_p_lt_two_pow_521 : p521_p < 2 ^ 521 := by
  unfold p521_p; norm_num

private theorem p521_p_odd : p521_p % 2 = 1 := by
  unfold p521_p; norm_num

/-- Injective 523-bit SEC1-style compressed encoding of every point `P : p521_affCurve.Point`:
- bit `0`: `false` for `0` (infinity), `true` for affine `(x, y)`,
- bits `1..521`: little-endian `521`-bit `x.val`,
- bit `522`: `y.val % 2 = 1`. -/
def p521EncodeCompressed (P : p521_affCurve.Point) : Cube 523 :=
  match P with
  | .zero => fun _ => false
  | .some x y _ =>
      fun i =>
        if i.val = 0 then true
        else if h : i.val ≤ 521 then
          encodeNat 521 x.val ⟨i.val - 1, by omega⟩
        else
          decide (y.val % 2 = 1)

private theorem p521EncodeCompressed_zero_flag (x y : ZMod p521_p)
    (h : p521_affCurve.Nonsingular x y) :
    p521EncodeCompressed (.some x y h) ⟨0, by decide⟩ = true := rfl

private theorem p521EncodeCompressed_x_bit (x y : ZMod p521_p)
    (h : p521_affCurve.Nonsingular x y) (j : Fin 521) :
    p521EncodeCompressed (.some x y h) ⟨j.val + 1, by omega⟩ = encodeNat 521 x.val j := by
  unfold p521EncodeCompressed
  have h1 : j.val + 1 ≠ 0 := by omega
  have h2 : j.val + 1 ≤ 521 := by omega
  dsimp only
  rw [ite_eq_right h1, dite_eq_left h2]
  rfl

private theorem p521EncodeCompressed_sign_bit (x y : ZMod p521_p)
    (h : p521_affCurve.Nonsingular x y) :
    p521EncodeCompressed (.some x y h) ⟨522, by decide⟩ = decide (y.val % 2 = 1) := by
  unfold p521EncodeCompressed
  dsimp only
  rw [ite_eq_right (show (522 : ℕ) ≠ 0 by decide), dite_eq_right (show ¬ (522 ≤ 521) by decide)]

private theorem p521_val_parity_ne_neg {y : ZMod p521_p} (hy : y ≠ 0) :
    decide ((-y).val % 2 = 1) ≠ decide (y.val % 2 = 1) := by
  have : NeZero p521_p := ⟨p521_p_prime.ne_zero⟩
  have hneg : (-y).val = p521_p - y.val := by
    rw [ZMod.neg_val, ite_eq_right hy]
  have hlt : y.val < p521_p := ZMod.val_lt y
  have hodd : p521_p % 2 = 1 := p521_p_odd
  rw [hneg]
  generalize y.val = m at hlt
  generalize p521_p = q at hlt hodd
  by_cases h : m % 2 = 1
  · rw [decide_eq_true h, decide_eq_false (by omega)]; decide
  · rw [decide_eq_false h, decide_eq_true (by omega)]; decide

/-- **Injectivity of 523-Bit Compressed `NIST P-521` Point Encoding:** -/
theorem p521EncodeCompressed_injective : Function.Injective p521EncodeCompressed := by
  have : NeZero p521_p := ⟨p521_p_prime.ne_zero⟩
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have h0 := congrFun hPQ ⟨0, by decide⟩
      simp [p521EncodeCompressed] at h0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      have h0 := congrFun hPQ ⟨0, by decide⟩
      simp [p521EncodeCompressed] at h0
    | some x₂ y₂ h₂ =>
      have hx_enc : encodeNat 521 x₁.val = encodeNat 521 x₂.val := by
        funext j
        have hj := congrFun hPQ ⟨j.val + 1, by omega⟩
        rwa [p521EncodeCompressed_x_bit, p521EncodeCompressed_x_bit] at hj
      have hx_val : x₁.val = x₂.val :=
        encodeNat_injective_on
          (lt_trans (ZMod.val_lt x₁) p521_p_lt_two_pow_521)
          (lt_trans (ZMod.val_lt x₂) p521_p_lt_two_pow_521) hx_enc
      have hx : x₁ = x₂ := ZMod.val_injective p521_p hx_val
      subst hx
      have hsq : y₁ ^ 2 = y₂ ^ 2 := by
        have he1 := (p521_affCurve.equation_iff x₁ y₁).mp h₁.left
        have he2 := (p521_affCurve.equation_iff x₁ y₂).mp h₂.left
        change y₁ ^ 2 + 0 * x₁ * y₁ + 0 * y₁ = x₁ ^ 3 + 0 * x₁ ^ 2 + (-3 : ZMod p521_p) * x₁ + (p521_b : ZMod p521_p) at he1
        change y₂ ^ 2 + 0 * x₁ * y₂ + 0 * y₂ = x₁ ^ 3 + 0 * x₁ ^ 2 + (-3 : ZMod p521_p) * x₁ + (p521_b : ZMod p521_p) at he2
        simp only [zero_mul, add_zero] at he1 he2
        exact he1.trans he2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
      · rfl
      · exfalso
        have hs := congrFun hPQ ⟨522, by decide⟩
        rw [p521EncodeCompressed_sign_bit, p521EncodeCompressed_sign_bit, hneg] at hs
        exact p521_val_parity_ne_neg (p521_y_ne_zero (h := h₂)) hs

/-- Injectively embed `Cube 520` (520-bit secret keys) into 523-bit compressed `NIST P-521` points. -/
noncomputable def shortKeyToCompressedP521 (x : Cube 520) : Cube 523 :=
  p521EncodeCompressed (shortKey521Equiv x).val

theorem shortKeyToCompressedP521_injective : Function.Injective shortKeyToCompressedP521 := by
  intro x y h
  exact shortKey521Equiv.injective (Subtype.ext (p521EncodeCompressed_injective h))

/-! ## Section 2: Nečiporuk General Branching Program & OBDD Floors on Literal `NIST P-521` -/

/-- Correctness of an `m`-key compressed `NIST P-521` element-distinctness Boolean function on
valid embedded 520-bit keys. -/
def BatchP521Correct {m : ℕ} (f : Cube (m * 523) → Bool) : Prop :=
  ∀ z : Fin m → Cube 520,
    f (pack (shortKeyToCompressedP521 ∘ z)) =
      decide (Function.Injective (shortKeyToCompressedP521 ∘ z))

private theorem p521_choose_groups (q r : ℕ) : q ^ r ≤ (r * q).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul : (r + 1) * q ^ (r + 1) ≤ ((r + 1) * q) * (r * q).choose r := by
      calc (r + 1) * q ^ (r + 1)
          = (r + 1) * q * q ^ r := by ring
        _ ≤ ((r + 1) * q) * (r * q).choose r := Nat.mul_le_mul_left _ ih
    have hch : ((r + 1) * q) * (r * q).choose r ≤ (r + 1) * ((r + 1) * q).choose (r + 1) := by
      have h1 : (r + 1) * ((r + 1) * q).choose (r + 1) =
          ((r + 1) * q) * ((r + 1) * q - 1).choose r := by
        cases hq : q with
        | zero => simp
        | succ q' =>
          have hpos : 1 ≤ (r + 1) * (q' + 1) := by nlinarith
          have hs := Nat.add_one_mul_choose_eq ((r + 1) * (q' + 1) - 1) r
          rw [Nat.sub_add_cancel hpos] at hs
          linarith
      rw [h1]
      cases hq : q with
      | zero => simp
      | succ q' =>
        have hle : r * (q' + 1) ≤ (r + 1) * (q' + 1) - 1 := by
          have hexp : (r + 1) * (q' + 1) = r * (q' + 1) + q' + 1 := by ring
          omega
        exact Nat.mul_le_mul_left _ (Nat.choose_le_choose r hle)
    exact Nat.le_of_mul_le_mul_left (hmul.trans hch) (by omega)

private theorem p521_subfunc_count {m : ℕ} {f : Cube (m * 523) → Bool}
    (hf : BatchP521Correct f) (hm : m ≤ 2 ^ 260) (L : Finset (Fin m)) (hr : L.card < m) :
    (2 ^ 520).choose L.card ≤ subfuncCount f (keyBits 523 Lᶜ) := by
  have hc := distinct_subfunctions shortKeyToCompressedP521 f (fun z => by
    simpa only [shortKeyToCompressedP521_injective.of_comp_iff] using hf z)
    L (by
      have hpow : 2 ^ 260 ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      have hcard : Fintype.card (Cube 520) = 2 ^ 520 := by simp [Cube]
      rw [hcard]; omega) hr
  simpa [Cube] using hc

private theorem p521_bp_linear {m : ℕ} (P : BranchingProgram (m * 523))
    (hf : BatchP521Correct P.eval) (hm : m ≤ 2 ^ 260) (h2 : 2 ≤ m) : m ≤ P.size := by
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j => keyBits 523 {j}) := by
    intro a _ b _ hn
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp [keyBits] at hi hj
    exact hn (hi.symm.trans hj)
  have hk : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ∀ c < (1 : ℕ), (c + 2) ^ (2 * c + 1) < subfuncCount P.eval (keyBits 523 {j}) := by
    intro j _ c hc
    have hc0 : c = 0 := by omega
    subst hc0
    have hsub := p521_subfunc_count hf hm {j}ᶜ (by simp [Finset.card_compl]; omega)
    simp [Finset.card_compl] at hsub
    have hg := p521_choose_groups 4 (m - 1)
    have hD : (m - 1) * 4 ≤ 2 ^ 520 := by
      have hpow : 2 ^ 260 * 4 ≤ 2 ^ 520 := by norm_num
      exact (Nat.mul_le_mul_right 4 (show m - 1 ≤ 2 ^ 260 by omega)).trans hpow
    have h4 : 4 ^ 1 ≤ 4 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := h4.trans (hg.trans (Nat.choose_le_choose (m - 1) hD))
    norm_num at hh
    omega
  have hlow := neciporuk_bp_lower (Finset.univ : Finset (Fin m))
    (fun j => keyBits 523 {j}) hdisj P (fun _ => 1) hk
  simpa using hlow

/-- **HEADLINE — Nečiporuk Logarithmic Branching-Program Floor on Literal `NIST P-521` (`m ≤ 2^260`):**
For every `m ≤ 2^260` (`+140` bits wider range than `secp256k1`'s `2^120`!), every unrestricted
general Boolean branching program `P : BranchingProgram (m * 523)` deciding `m`-key distinctness on
compressed `NIST P-521` points satisfies `m * ((m - 1) * 260) ≤ (2 * P.size + m) * Nat.clog 2 (P.size + 2)`. -/
theorem p521_batch_distinct_bp_log {m : ℕ} (P : BranchingProgram (m * 523))
    (hf : BatchP521Correct P.eval) (hm : m ≤ 2 ^ 260) :
    m * ((m - 1) * 260) ≤ (2 * P.size + m) * Nat.clog 2 (P.size + 2) := by
  have hblock (j : Fin m) : 2 ^ ((m - 1) * 260) ≤ subfuncCount P.eval (keyBits 523 {j}) := by
    rw [mul_comm (m - 1) 260, pow_mul]
    have hD : (m - 1) * 2 ^ 260 ≤ 2 ^ 520 := by
      have h520 : 2 ^ 260 * 2 ^ 260 = 2 ^ 520 := by rw [← pow_add]
      exact (Nat.mul_le_mul_right (2 ^ 260) (show m - 1 ≤ 2 ^ 260 by omega)).trans h520.le
    exact (p521_choose_groups (2 ^ 260) (m - 1)).trans
      ((Nat.choose_le_choose (m - 1) hD).trans
        (by simpa [Finset.card_compl] using
          p521_subfunc_count hf hm {j}ᶜ (by have := j.isLt; simp [Finset.card_compl]; omega)))
  have hprod := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin m))) (fun j _ => hblock j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hprod
  have hle : 2 ^ (((m - 1) * 260) * m) ≤ (P.size + 2) ^ (2 * P.size + m) :=
    hprod.trans (neciporuk_bp_product P)
  rw [mul_comm ((m - 1) * 260) m] at hle
  have hpow : (P.size + 2) ^ (2 * P.size + m) ≤ 2 ^ ((2 * P.size + m) * Nat.clog 2 (P.size + 2)) := by
    rw [mul_comm (2 * P.size + m), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (P.size + 2)) _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hle.trans hpow)

/-- **HEADLINE — Unconditional Quadratic General Branching-Program Floor (`m² ≤ 8 · P.size`) on Literal `NIST P-521`:**
Holds uniformly across `2 ≤ m ≤ 2 ^ 260` (`+140` bits range over `secp256k1`)! -/
theorem p521_batch_distinct_bp_quadratic {m : ℕ} (P : BranchingProgram (m * 523))
    (hf : BatchP521Correct P.eval) (hm : m ≤ 2 ^ 260) (h2 : 2 ≤ m) :
    m * m ≤ 8 * P.size := by
  by_cases hbig : m * m ≤ P.size
  · omega
  have hm2 : m * m ≤ 2 ^ 520 := by
    simpa only [← pow_add] using Nat.mul_le_mul hm hm
  have hlog : Nat.clog 2 (P.size + 2) ≤ 521 :=
    Nat.clog_le_of_le_pow (by
      have : 2 ^ 520 + 2 ≤ 2 ^ 521 := by norm_num
      omega)
  have hlin := p521_bp_linear P hf hm h2
  have h := (p521_batch_distinct_bp_log P hf hm).trans
    (Nat.mul_le_mul (show 2 * P.size + m ≤ 3 * P.size by omega) hlog)
  have he : m - 1 + 1 = m := by omega
  nlinarith only [h, hlin, congrArg (m * ·) he]

/-- **HEADLINE — Exponential Split-Equality OBDD Width & Size Floor (`p521_n ≤ O.width l ≤ O.size`, `> 2^520`) on Literal `NIST P-521`:** -/
theorem p521_split_equality_obdd (O : OBDD (2 * 523))
    (hO : ∀ z : Fin 2 → p521_affCurve.Point,
      O.eval (pack (p521EncodeCompressed ∘ z)) = decide (z 0 = z 1))
    (l r : List (Fin (2 * 523))) (ho : O.queryOrder = l ++ r)
    (hr : r.toFinset = keyBits 523 ({0} : Finset (Fin 2))ᶜ) :
    p521_n ≤ O.width l ∧ p521_n ≤ O.size := by
  have h2 : 2 ≤ Fintype.card p521_affCurve.Point := by
    rw [p521_fintype_card_eq_n]
    exact p521_n_prime.two_le
  have hw := split_equality_obdd p521EncodeCompressed O h2 hO l r ho hr
  rw [p521_fintype_card_eq_n] at hw
  exact ⟨hw, hw.trans (O.width_le_size ho)⟩

/-! ## Section 3: 1-Pass & `p`-Pass Streaming / Sketch Space Floors on Literal `NIST P-521` -/

noncomputable def p521CompressedKey (i : ℕ) : Cube 523 :=
  p521EncodeCompressed ((i + 1) • p521_G)

private theorem p521CompressedKey_injective {m : ℕ} (hm : m ≤ 2 ^ 519) :
    Function.Injective (fun idx : Fin (2 * m) => p521CompressedKey idx.val) := by
  intro i j hij
  have hpt : (i.val + 1) • p521_G = (j.val + 1) • p521_G :=
    p521EncodeCompressed_injective hij
  have h2m : 2 * m + 1 < p521_n := by
    have hpow : 2 * 2 ^ 519 + 1 < p521_n := by unfold p521_n; norm_num
    omega
  have hd := congrArg p521Dlog hpt
  rw [p521Dlog_nsmul (by omega), p521Dlog_nsmul (by omega)] at hd
  exact Fin.ext (by omega)

/-- Length-`(m + 1)` stream of valid nonzero 523-bit compressed `NIST P-521` keys with a duplicate
iff `x j = true`. -/
noncomputable def p521DuplicateStream (m : ℕ) (x : Fin m → Bool) (j : Fin m) : List (Cube 523) :=
  fixedLenPrefix m (fun idx : Fin (2 * m) => p521CompressedKey idx.val) x ++ [p521CompressedKey j.val]

/-- **HEADLINE — Deterministic 1-Pass `NIST P-521` Duplicate-Key Streaming Space Floor (`m ≤ S`, `m ≤ 2^519`):** -/
theorem p521_stream_duplicate_exact_space_ge {m S : ℕ} (hm : m ≤ 2 ^ 519)
    (A : StreamingAlgo (Cube 523) S Bool)
    (hA : ∀ s : List (Cube 523), s.length = m + 1 →
      (∀ k ∈ s, ∃ scalar : ℕ, 1 ≤ scalar ∧ scalar < p521_n ∧
        k = p521EncodeCompressed (scalar • p521_G)) →
      A.runPasses 1 s = hasDuplicate s) :
    m ≤ S := by
  apply index_1Pass_exact_space_ge A
    (fixedLenPrefix m (fun idx : Fin (2 * m) => p521CompressedKey idx.val))
    (fun j => [p521CompressedKey j.val])
  intro x j
  have h2m : 2 * m + 1 < p521_n := by
    have hpow : 2 * 2 ^ 519 + 1 < p521_n := by unfold p521_n; norm_num
    omega
  have hlen : (p521DuplicateStream m x j).length = m + 1 := by
    unfold p521DuplicateStream
    rw [List.length_append, fixedLenPrefix_length, List.length_singleton]
  have hvalid : ∀ k ∈ p521DuplicateStream m x j, ∃ scalar : ℕ, 1 ≤ scalar ∧ scalar < p521_n ∧
      k = p521EncodeCompressed (scalar • p521_G) := by
    intro k hk
    unfold p521DuplicateStream at hk
    rw [List.mem_append] at hk
    rcases hk with hk | hk
    · unfold fixedLenPrefix at hk
      rw [List.mem_map] at hk
      rcases hk with ⟨i, _, rfl⟩
      by_cases hx : x i = true
      · exact ⟨i.val + 1, by omega, by omega, by simp [hx]; rfl⟩
      · exact ⟨(m + i.val) + 1, by omega, by omega, by simp [hx]; rfl⟩
    · rw [List.mem_singleton] at hk
      exact ⟨j.val + 1, by omega, by omega, by simpa [p521CompressedKey] using hk⟩
  have hrun := hA (p521DuplicateStream m x j) hlen hvalid
  have hdup := fixedLenQuery_hasDuplicate m (fun idx : Fin (2 * m) => p521CompressedKey idx.val)
    (p521CompressedKey_injective hm) x j
  simpa [p521DuplicateStream, indexFn] using hrun.trans hdup

/-- **HEADLINE — Randomized 1-Pass `NIST P-521` Duplicate-Key Streaming Space Floor (`m / 4 ≤ S`, `m ≤ 2^519`):** -/
theorem p521_stream_duplicate_rand_space_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {m S : ℕ} (hm : m ≤ 2 ^ 519)
    (alg : RandStreamingAlgo Ω (Cube 523) S Bool)
    (hErr : 16 * ∑ ω : Ω,
      (Finset.univ.filter fun u : (Fin m → Bool) × Fin m =>
        (alg ω).runPasses 1 (p521DuplicateStream m u.1 u.2) ≠
          hasDuplicate (p521DuplicateStream m u.1 u.2)).card ≤
      Fintype.card Ω * (2 ^ m * m)) :
    3 * m ≤ 8 * (S + 1) ∧ m / 4 ≤ S := by
  let P : Ω → OneWayProtocol (Fin m → Bool) (Fin m) Bool S := fun ω =>
    streaming_1Pass_to_oneWay (alg ω)
      (fixedLenPrefix m (fun idx : Fin (2 * m) => p521CompressedKey idx.val))
      (fun j => [p521CompressedKey j.val])
  have hlin : 3 * m ≤ 8 * (S + 1) := by
    apply index_oneWay_rand_linear_16 P
    have heq : ∀ ω : Ω,
        indexErrorCount (P ω) =
          (Finset.univ.filter fun u : (Fin m → Bool) × Fin m =>
            (alg ω).runPasses 1 (p521DuplicateStream m u.1 u.2) ≠
              hasDuplicate (p521DuplicateStream m u.1 u.2)).card := by
      intro ω
      unfold indexErrorCount
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, streaming_1Pass_to_oneWay_eval]
      have hdup := fixedLenQuery_hasDuplicate m (fun idx : Fin (2 * m) => p521CompressedKey idx.val)
        (p521CompressedKey_injective hm) u.1 u.2
      unfold indexFn p521DuplicateStream
      rw [← hdup]
    simpa [heq] using hErr
  exact ⟨hlin, by omega⟩

/-- **HEADLINE — Multi-Pass (`p`-Pass) `NIST P-521` Public-Key Equality Streaming Floor (`521 ≤ (2p - 1) S`):**
`+265` bits stronger than `secp256k1`'s `256 ≤ (2p - 1) S`! -/
theorem p521_split_key_eq_pPass_streaming_ge {Γ : Type*} {p S : ℕ} (hp : 1 ≤ p)
    (A : StreamingAlgo Γ S Bool)
    (streamA streamB : p521_affCurve.Point → List Γ)
    (hA : ∀ x y : p521_affCurve.Point,
      A.runPasses p (streamA x ++ streamB y) = decide (x = y)) :
    p521_n ≤ 2 ^ ((2 * p - 1) * S) ∧ 521 ≤ (2 * p - 1) * S := by
  obtain ⟨P, hdepth, heval⟩ := streaming_pPass_to_commProtocol hp A streamA streamB
  have hf := bobOutput_fooling_family_lower_bound P
    (fun q y => A.out (A.runPass q (streamB y))) (fun x y => decide (x = y))
    (fun x y => (heval x y).trans (hA x y)) id id true
    (fun _ => by simp) (fun i j hij => Or.inl (by simpa using hij))
  rw [p521_fintype_card_eq_n] at hf
  have hpow : p521_n ≤ 2 ^ ((2 * p - 1) * S) :=
    hf.2.trans (Nat.pow_le_pow_right (by decide) hdepth)
  have hlt : 2 ^ 520 < p521_n := by unfold p521_n; norm_num
  exact ⟨hpow, Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlt.trans_le hpow))⟩

private theorem hadamard_rank_rat_p521 (n : ℕ) :
    (commMatrix ℚ (fun x y : Cube n => (walshChar x y : ℚ))).rank = 2 ^ n := by
  classical
  let H := commMatrix ℚ (fun x y : Cube n => (walshChar x y : ℚ))
  have hH : H * Hᵀ = Matrix.diagonal (fun _ : Cube n => (2 : ℚ) ^ n) := by
    ext x y
    rw [Matrix.mul_apply]
    change (∑ z, (walshChar x z : ℚ) * (walshChar y z : ℚ)) = _
    by_cases hxy : x = y
    · have h := walshChar_orthogonality x y
      rw [ite_eq_left hxy] at h
      simpa [Matrix.diagonal_apply, hxy] using (by exact_mod_cast h :
        (∑ z, (walshChar x z : ℚ) * (walshChar y z : ℚ)) = (2 : ℚ) ^ n)
    · have h := walshChar_orthogonality x y
      rw [ite_eq_right hxy] at h
      simpa [Matrix.diagonal_apply, hxy] using (by exact_mod_cast h :
        (∑ z, (walshChar x z : ℚ) * (walshChar y z : ℚ)) = 0)
  have hd : (H * Hᵀ).det ≠ 0 := by
    rw [hH, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (by decide))
  have hdet : H.det ≠ 0 := fun hn => hd (by rw [Matrix.det_mul, hn, zero_mul])
  have hcube : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
  rw [← hcube]
  exact Matrix.rank_of_det_ne_zero hdet

/-- **HEADLINE — Multi-Pass (`p`-Pass) `NIST P-521` Split-Key Inner-Product Streaming Floors:**
For ANY `p ≥ 1`, ANY stream alphabet `Γ`, and ANY `p`-pass `S`-bit streaming algorithm `A`:
- Accuracy `≥ 1/2 + 2⁻¹²⁸` (correlation `≥ 2^908`) forces **`128 ≤ (2 * p - 1) * S`**,
- Accuracy `≥ 3/4` (correlation `≥ 2^1039`) forces **`259 ≤ (2 * p - 1) * S`**,
- Exact computation forces **`520 ≤ (2 * p - 1) * S`** (`+265` bits over `secp256k1`!). -/
theorem p521_split_key_inner_prod_pPass_streaming_ge {Γ : Type*} {p S : ℕ} (hp : 1 ≤ p)
    (A : StreamingAlgo Γ S Bool)
    (streamA streamB : ShortKeys521 → List Γ) :
    let evalA : ShortKeys521 → ShortKeys521 → Bool :=
      fun P Q => A.runPasses p (streamA P ++ streamB Q)
    ((2 : ℤ) ^ 908 ≤ correlation evalA p521SplitInnerProd → 128 ≤ (2 * p - 1) * S) ∧
    ((2 : ℤ) ^ 1039 ≤ correlation evalA p521SplitInnerProd → 259 ≤ (2 * p - 1) * S) ∧
    ((∀ P Q, evalA P Q = p521SplitInnerProd P Q) → 520 ≤ (2 * p - 1) * S) := by
  intro evalA
  obtain ⟨P, hdepth, heval⟩ := streaming_pPass_to_commProtocol hp A streamA streamB
  let Q : CommProtocol (Cube 520) (Cube 520) (Fin (2 ^ S)) :=
    P.comap shortKey521Equiv shortKey521Equiv
  let finish : Fin (2 ^ S) → Cube 520 → Bool :=
    fun q y => A.out (A.runPass q (streamB (shortKey521Equiv y)))
  have hQeval : ∀ x y : Cube 520,
      finish (Q.eval x y) y = evalA (shortKey521Equiv x) (shortKey521Equiv y) := by
    intro x y; simp [Q, finish, evalA, heval]
  have hQdepth : Q.depth ≤ (2 * p - 1) * S := by simpa [Q] using hdepth
  have hcorr : correlation (fun x y => finish (Q.eval x y) y) innerProdMod2 =
      correlation evalA p521SplitInnerProd := by
    unfold correlation
    calc
      _ = ∑ x : Cube 520, ∑ y : Cube 520,
          boolSign (evalA (shortKey521Equiv x) (shortKey521Equiv y)) *
            boolSign (p521SplitInnerProd (shortKey521Equiv x) (shortKey521Equiv y)) := by
        simp only [hQeval, p521SplitInnerProd_equiv]
      _ = ∑ x : Cube 520, ∑ Q : ShortKeys521,
          boolSign (evalA (shortKey521Equiv x) Q) *
            boolSign (p521SplitInnerProd (shortKey521Equiv x) Q) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Equiv.sum_comp shortKey521Equiv
          (fun Q => boolSign (evalA (shortKey521Equiv x) Q) *
            boolSign (p521SplitInnerProd (shortKey521Equiv x) Q))
      _ = _ := Equiv.sum_comp shortKey521Equiv
        (fun P => ∑ Q, boolSign (evalA P Q) * boolSign (p521SplitInnerProd P Q))
  have hfromCorr : ∀ d : ℕ, (2 : ℤ) ^ (d + 780) ≤ correlation evalA p521SplitInnerProd →
      d ≤ (2 * p - 1) * S := by
    intro d hge
    have hle := (hcorr.symm ▸ hge).trans
      (bobOutput_innerProd_correlation_le (n := 520) (k := 780) (by decide) Q finish)
    rw [pow_add] at hle
    have hLeaves : 2 ^ d ≤ Q.leafCount := by
      exact_mod_cast le_of_mul_le_mul_right hle (by positivity : (0 : ℤ) < (2 : ℤ) ^ 780)
    have hd : d ≤ Q.depth :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (hLeaves.trans Q.leafCount_le_two_pow_depth)
    exact hd.trans hQdepth
  refine ⟨fun h => hfromCorr 128 h, fun h => hfromCorr 259 h, fun hexact => ?_⟩
  have hrk := bobOutput_log_rank_lower_bound Q finish (fun b => (boolSign b : ℚ))
    (fun x y => (walshChar x y : ℚ)) (fun x y => by
      rw [hQeval, hexact, p521SplitInnerProd_equiv, walshChar_eq_boolSign])
  rw [hadamard_rank_rat_p521] at hrk
  have hd : 520 ≤ Q.depth :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hrk.1.trans hrk.2)
  exact hd.trans hQdepth

/-- **HEADLINE — Randomized Multi-Pass `NIST P-521` Split-Key Inner-Product Streaming Floors:** -/
theorem p521_split_key_inner_prod_pPass_rand_streaming_ge
    {Ω Γ : Type*} [Fintype Ω] [Nonempty Ω] {p S : ℕ} (hp : 1 ≤ p)
    (alg : RandStreamingAlgo Ω Γ S Bool)
    (streamA streamB : ShortKeys521 → List Γ) :
    let corrOf : Ω → ℤ := fun ω =>
      correlation (fun P Q => (alg ω).runPasses p (streamA P ++ streamB Q)) p521SplitInnerProd
    ((Fintype.card Ω : ℤ) * (2 : ℤ) ^ 908 ≤ ∑ ω : Ω, corrOf ω → 128 ≤ (2 * p - 1) * S) ∧
    ((Fintype.card Ω : ℤ) * (2 : ℤ) ^ 1039 ≤ ∑ ω : Ω, corrOf ω → 259 ≤ (2 * p - 1) * S) := by
  intro corrOf
  have hpos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ωStar, hω⟩ := exists_max_int_seed corrOf
  have hbase := p521_split_key_inner_prod_pPass_streaming_ge hp (alg ωStar) streamA streamB
  refine ⟨fun h => hbase.1 ?_, fun h => hbase.2.1 ?_⟩
  · exact le_of_mul_le_mul_left (h.trans hω) hpos
  · exact le_of_mul_le_mul_left (h.trans hω) hpos

/-! ## Section 4: Quadratic `MultiOutputBP` Time-Space Tradeoff on Compressed `NIST P-521` Cauchy Multi-Scalar Multiplication -/

private theorem nsmul_mod_p521_local (k : ℕ) (P : p521_affCurve.Point) :
    (k % p521_n) • P = k • P := by
  have hdiv := Nat.div_add_mod k p521_n
  conv_rhs =>
    rw [← hdiv, add_nsmul, mul_comm, mul_nsmul, p521_point_order_dvd_n, zero_add]

private theorem p521ScalarEquiv_add (a b : ZMod p521_n) :
    p521ScalarEquiv (a + b) = p521ScalarEquiv a + p521ScalarEquiv b := by
  change (a + b).val • p521_G = a.val • p521_G + b.val • p521_G
  rw [ZMod.val_add, nsmul_mod_p521_local, add_nsmul]

private theorem p521ScalarEquiv_mul (a b : ZMod p521_n) :
    p521ScalarEquiv (a * b) = zmodSMul p521_n a (p521ScalarEquiv b) := by
  change (a * b).val • p521_G = a.val • (b.val • p521_G)
  rw [ZMod.val_mul, nsmul_mod_p521_local, mul_comm, mul_nsmul]

private theorem p521ScalarEquiv_zero : p521ScalarEquiv 0 = 0 := by
  change (0 : ZMod p521_n).val • p521_G = 0
  rw [ZMod.val_zero, zero_nsmul]

private theorem p521_sum_scalar {m : ℕ} (c : Fin m → ZMod p521_n)
    (x : Fin m → p521_affCurve.Point) :
    p521ScalarEquiv (∑ j, c j * p521ScalarEquiv.symm (x j)) =
      ∑ j, zmodSMul p521_n (c j) (x j) := by
  have hfin : ∀ s : Finset (Fin m),
      p521ScalarEquiv (∑ j ∈ s, c j * p521ScalarEquiv.symm (x j)) =
        ∑ j ∈ s, zmodSMul p521_n (c j) (x j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using p521ScalarEquiv_zero
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, p521ScalarEquiv_add, ih,
        p521ScalarEquiv_mul, p521ScalarEquiv.apply_symm_apply]
  exact hfin Finset.univ

private theorem p521_program_truth {m : ℕ} (A : Fin m → Fin m → ZMod p521_n)
    (x : Fin m → p521_affCurve.Point) :
    linearProgramTruth A p521ScalarEquiv x =
      Finset.univ.image (fun i => (i, ∑ j, zmodSMul p521_n (A i j) (x j))) := by
  unfold linearProgramTruth
  congr 1
  funext i
  exact congrArg (Prod.mk i) (p521_sum_scalar (A i) x)

/-- **HEADLINE — Unrestricted `NIST P-521` Multi-Output Branching Program Cauchy Epoch Floor:** -/
theorem p521_cauchy_time_width {m T W : ℕ}
    (P : MultiOutputBP (Fin m) p521_affCurve.Point (Fin m) p521_affCurve.Point T W)
    (a b : Fin m → ZMod p521_n) (ha : Function.Injective a) (hb : Function.Injective b)
    (hne : ∀ i j, a i + b j ≠ 0) (q k r : ℕ)
    (hT : T = q * k) (hr : 0 < r) (hm : q * (r - 1) < m) (hkr : k + r ≤ m)
    (correct : ∀ x, P.outputs x =
      Finset.univ.image fun i => (i, ∑ j, zmodSMul p521_n (cauchyCoefficients a b i j) (x j))) :
    p521_n ^ r ≤ q * W := by
  have : Fact p521_n.Prime := ⟨p521_n_prime⟩
  rw [← p521_fintype_card_eq_n]
  exact linearProgram_time_width P _ (cauchyCoefficients_nonsingular a b ha hb hne)
    p521ScalarEquiv q k r hT hr hm hkr (fun x => (correct x).trans (p521_program_truth _ x).symm)

/-- Valid 523-bit compressed `NIST P-521` point encodings. -/
noncomputable abbrev CompressedP521 : Type := Set.range p521EncodeCompressed

noncomputable def compressedP521Equiv : p521_affCurve.Point ≃ CompressedP521 :=
  Equiv.ofInjective _ p521EncodeCompressed_injective

open Classical in
noncomputable instance : Fintype CompressedP521 :=
  Fintype.ofEquiv p521_affCurve.Point compressedP521Equiv

/-- **HEADLINE — Quadratic Space-Time Floor (`520 · m² ≤ 6 · T · (S + log₂(T+1) + 1)`) on Compressed `NIST P-521`:**
Holds uniformly across `2 ≤ m ≤ 2 ^ 260` (`+265` bits/coeff and `+140` bits range over `secp256k1`!). -/
theorem p521_compressed_cauchy_time_space {m T S : ℕ}
    (P : MultiOutputBP (Fin m) CompressedP521 (Fin m) CompressedP521 T (2 ^ S))
    (hm : 2 ≤ m) (hm' : m ≤ 2 ^ 260)
    (correct : ∀ x, P.outputs x = Finset.univ.image fun i =>
      (i, compressedP521Equiv (∑ j, zmodSMul p521_n (cauchyCoefficients
        (fun i : Fin m => (i.val : ZMod p521_n)) (fun j : Fin m => ((j.val + 1 : ℕ) : ZMod p521_n))
        i j) (compressedP521Equiv.symm (x j))))) :
    m * m * 520 ≤ 6 * T * (S + (T + 1).log2 + 1) := by
  have : Fact p521_n.Prime := ⟨p521_n_prime⟩
  have : NeZero p521_n := ⟨p521_n_prime.ne_zero⟩
  let a (i : Fin m) : ZMod p521_n := i.val
  let b (j : Fin m) : ZMod p521_n := (j.val + 1 : ℕ)
  have size : 2 * m < p521_n := by
    have h : 2 * 2 ^ 260 < p521_n := by unfold p521_n; norm_num
    exact (Nat.mul_le_mul_left 2 hm').trans_lt h
  have ha : Function.Injective a := by
    intro i j h
    have eq := congrArg ZMod.val h
    change (i.val : ZMod p521_n).val = (j.val : ZMod p521_n).val at eq
    rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega),
      ZMod.val_natCast_of_lt (by have := j.isLt; omega)] at eq
    exact Fin.ext eq
  have hb : Function.Injective b := by
    intro i j h
    have eq := congrArg ZMod.val h
    change ((i.val + 1 : ℕ) : ZMod p521_n).val = ((j.val + 1 : ℕ) : ZMod p521_n).val at eq
    rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega),
      ZMod.val_natCast_of_lt (by have := j.isLt; omega)] at eq
    exact Fin.ext (by omega)
  have hne (i j : Fin m) : a i + b j ≠ 0 := by
    intro hz
    have eq := congrArg ZMod.val hz
    change ((i.val : ZMod p521_n) + ((j.val + 1 : ℕ) : ZMod p521_n)).val = (0 : ZMod p521_n).val at eq
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by have := i.isLt; have := j.isLt; omega),
      ZMod.val_zero] at eq
    omega
  let e : ZMod p521_n ≃ CompressedP521 := p521ScalarEquiv.trans compressedP521Equiv
  have hcard : Fintype.card CompressedP521 = p521_n := by
    rw [Fintype.card_congr compressedP521Equiv.symm, p521_fintype_card_eq_n]
  have hlog : p521_n.log2 = 520 := by
    rw [Nat.log2_eq_log_two]
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) p521_n_prime.ne_zero).mpr
        (by unfold p521_n; norm_num))
    · exact (Nat.le_log_iff_pow_le (by decide) p521_n_prime.ne_zero).mpr
        (by unfold p521_n; norm_num)
  have htruth : ∀ x, P.outputs x = linearProgramTruth (cauchyCoefficients a b) e x := by
    intro x
    rw [correct x]
    unfold linearProgramTruth
    congr 1
    funext i
    apply congrArg (Prod.mk i)
    change compressedP521Equiv (∑ j, zmodSMul p521_n (cauchyCoefficients a b i j)
        (compressedP521Equiv.symm (x j))) =
      compressedP521Equiv (p521ScalarEquiv (∑ j, cauchyCoefficients a b i j *
        p521ScalarEquiv.symm (compressedP521Equiv.symm (x j))))
    rw [p521_sum_scalar]
  have hts := linearProgram_time_space P (cauchyCoefficients a b)
    (cauchyCoefficients_nonsingular a b ha hb hne) e hm htruth
  rwa [hcard, hlog] at hts

/-! ## Section 5: Adaptive Static Cell-Probe Data-Structure Wall on Literal `NIST P-521` -/

/-- Adaptive `t`-probe decision tree reading `w`-bit words from `S` memory cells. -/
inductive ProbeTree (S w : ℕ) (Out : Type*) : ℕ → Type _ where
  | leaf (val : Out) : ProbeTree S w Out 0
  | probe {t : ℕ} (addr : Fin S) (next : (Fin w → Bool) → ProbeTree S w Out t) :
      ProbeTree S w Out (t + 1)

def ProbeTree.eval {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin S → Fin w → Bool) → Out
  | 0, .leaf v, _ => v
  | _ + 1, .probe a next, tbl => (next (tbl a)).eval tbl

def ProbeTree.fullTrace {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin S → Fin w → Bool) → Fin t → Fin S × (Fin w → Bool)
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .probe a next, tbl => Fin.cons (a, tbl a) ((next (tbl a)).fullTrace tbl)

def ProbeTree.matchesTrace {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin t → Fin S × (Fin w → Bool)) → Prop
  | 0, .leaf _, _ => True
  | _ + 1, .probe a next, τ => (τ 0).1 = a ∧ (next (τ 0).2).matchesTrace (Fin.tail τ)

def ProbeTree.evalTrace {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ}, ProbeTree S w Out t → (Fin t → Fin S × (Fin w → Bool)) → Out
  | 0, .leaf v, _ => v
  | _ + 1, .probe _ next, τ => (next (τ 0).2).evalTrace (Fin.tail τ)

def tableMatchesTrace {S w t : ℕ} (tbl : Fin S → Fin w → Bool)
    (τ : Fin t → Fin S × (Fin w → Bool)) : Prop :=
  ∀ i : Fin t, tbl (τ i).1 = (τ i).2

private theorem probeTree_matches_iff {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ} (T : ProbeTree S w Out t) (tbl : Fin S → Fin w → Bool)
      (τ : Fin t → Fin S × (Fin w → Bool)),
      (T.matchesTrace τ ∧ tableMatchesTrace tbl τ) ↔ T.fullTrace tbl = τ
  | 0, .leaf _, _, τ => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; exact ⟨trivial, fun i => Fin.elim0 i⟩
  | _ + 1, .probe a next, tbl, τ => by
    constructor
    · rintro ⟨⟨ha, hrest⟩, htbl⟩
      have h0 : (a, tbl a) = τ 0 := by
        have h := htbl 0; rw [ha] at h; exact Prod.ext ha.symm h
      have htail : (next (tbl a)).fullTrace tbl = Fin.tail τ := by
        have hv : tbl a = (τ 0).2 := by rw [← ha]; exact htbl 0
        rw [hv]
        exact (probeTree_matches_iff (next (τ 0).2) tbl (Fin.tail τ)).mp
          ⟨hrest, fun i => htbl i.succ⟩
      unfold ProbeTree.fullTrace
      funext i
      cases i using Fin.cases with
      | zero => simpa using h0
      | succ j => simpa [Fin.tail] using congrFun htail j
    · intro heq
      have h0 := congrFun heq 0
      simp only [ProbeTree.fullTrace, Fin.cons_zero] at h0
      have ha : (τ 0).1 = a := (congrArg Prod.fst h0).symm
      have hv : tbl a = (τ 0).2 := congrArg Prod.snd h0
      have htail : (next (τ 0).2).fullTrace tbl = Fin.tail τ := by
        rw [← hv]; funext j
        have hj := congrFun heq j.succ
        simpa [ProbeTree.fullTrace, Fin.tail] using hj
      obtain ⟨hrest, htbl_tail⟩ := (probeTree_matches_iff (next (τ 0).2) tbl (Fin.tail τ)).mpr htail
      refine ⟨⟨ha, hrest⟩, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => rw [ha, hv]
      | succ j => exact htbl_tail j

private theorem probeTree_evalTrace_fullTrace {S w : ℕ} {Out : Type*} :
    ∀ {t : ℕ} (T : ProbeTree S w Out t) (tbl : Fin S → Fin w → Bool),
      T.evalTrace (T.fullTrace tbl) = T.eval tbl
  | 0, .leaf _, _ => rfl
  | _ + 1, .probe a next, tbl => by
    simpa [ProbeTree.evalTrace, ProbeTree.fullTrace, ProbeTree.eval, Fin.tail] using
      probeTree_evalTrace_fullTrace (next (tbl a)) tbl

/-- Adaptive static `(S, w, t)` cell-probe data structure answering queries `Q` on database `DB`. -/
structure AdaptiveCellProbeDataStruct (Q DB : Type*) (S w : ℕ) (Out : Type*) (t : ℕ) : Type _ where
  preprocess : DB → (Fin S → Fin w → Bool)
  queryTree : Q → ProbeTree S w Out t

def AdaptiveCellProbeDataStruct.eval {Q DB : Type*} {S w : ℕ} {Out : Type*} {t : ℕ}
    (D : AdaptiveCellProbeDataStruct Q DB S w Out t) (q : Q) (db : DB) : Out :=
  (D.queryTree q).eval (D.preprocess db)

/-- **HEADLINE — Unconditional Adaptive Static Cell-Probe Wall on Literal `NIST P-521`:**
Every adaptive `t`-probe cell-probe data structure with `S` memory cells of `w` bits answering
`p521SplitInnerProd` on pairs of 520-bit `NIST P-521` keys satisfies:
**`2 ^ 520 ≤ (S * 2 ^ w) ^ t`** and **`520 ≤ t * (Nat.clog 2 S + w)`** (`+265` bits over `secp256k1`!). -/
theorem p521_cellProbe_floor {S w t : ℕ}
    (D : AdaptiveCellProbeDataStruct ShortKeys521 ShortKeys521 S w Bool t)
    (hD : ∀ P Q, D.eval P Q = p521SplitInnerProd P Q) :
    2 ^ 520 ≤ (S * 2 ^ w) ^ t ∧ 520 ≤ t * (Nat.clog 2 S + w) := by
  classical
  let TraceType := Fin t → Fin S × (Fin w → Bool)
  let R : ℕ := (S * 2 ^ w) ^ t
  have hcard : Fintype.card TraceType = R := by
    simp [TraceType, R, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  let eT : TraceType ≃ Fin R := Fintype.equivFinOfCardEq hcard
  let A : Matrix (Cube 520) (Fin R) ℝ := Matrix.of fun x k =>
    let τ := eT.symm k
    if (D.queryTree (shortKey521Equiv x)).matchesTrace τ then
      (boolSign ((D.queryTree (shortKey521Equiv x)).evalTrace τ) : ℝ)
    else 0
  let B : Matrix (Fin R) (Cube 520) ℝ := Matrix.of fun k y =>
    if tableMatchesTrace (D.preprocess (shortKey521Equiv y)) (eT.symm k) then 1 else 0
  have hfact : HasRealFact R (ipMatrix 520) := by
    refine ⟨A, B, ?_⟩
    ext x y
    rw [Matrix.mul_apply]
    let τ₀ := (D.queryTree (shortKey521Equiv x)).fullTrace (D.preprocess (shortKey521Equiv y))
    have hsum : ∑ k : Fin R, A x k * B k y =
        (boolSign (p521SplitInnerProd (shortKey521Equiv x) (shortKey521Equiv y)) : ℝ) := by
      rw [Finset.sum_eq_single (eT τ₀)]
      · simp only [A, B, Matrix.of_apply, Equiv.symm_apply_apply]
        have hmt := (probeTree_matches_iff (D.queryTree (shortKey521Equiv x))
          (D.preprocess (shortKey521Equiv y)) τ₀).mpr rfl
        rw [ite_eq_left hmt.1, ite_eq_left hmt.2, mul_one, probeTree_evalTrace_fullTrace]
        change (boolSign (D.eval (shortKey521Equiv x) (shortKey521Equiv y)) : ℝ) = _
        rw [hD]
      · intro k _ hne
        simp only [A, B, Matrix.of_apply]
        by_cases hm : (D.queryTree (shortKey521Equiv x)).matchesTrace (eT.symm k) ∧
            tableMatchesTrace (D.preprocess (shortKey521Equiv y)) (eT.symm k)
        · exfalso
          have heq := (probeTree_matches_iff (D.queryTree (shortKey521Equiv x))
            (D.preprocess (shortKey521Equiv y)) (eT.symm k)).mp hm
          exact hne (eT.symm.injective (by simpa [τ₀] using heq.symm))
        · by_cases h1 : (D.queryTree (shortKey521Equiv x)).matchesTrace (eT.symm k)
          · have h2 : ¬ tableMatchesTrace (D.preprocess (shortKey521Equiv y)) (eT.symm k) :=
              fun h => hm ⟨h1, h⟩
            simp [h1, h2]
          · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [ipMatrix, boolSignMatrix, Matrix.of_apply, p521SplitInnerProd_equiv] using hsum.symm
  have hrk : (ipMatrix 520).rank ≤ R := hasRealFact_implies_rank_le hfact
  rw [ipMatrix_realRank] at hrk
  have hlog : 520 ≤ t * (Nat.clog 2 S + w) := by
    have hS : S * 2 ^ w ≤ 2 ^ (Nat.clog 2 S + w) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right (2 ^ w) (Nat.le_pow_clog (by decide) S)
    have hpow : (S * 2 ^ w) ^ t ≤ 2 ^ (t * (Nat.clog 2 S + w)) := by
      rw [mul_comm t, pow_mul]
      exact Nat.pow_le_pow_left hS t
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hrk.trans hpow)
  exact ⟨hrk, hlog⟩

/-! ## Section 6: Entanglement-Assisted Quantum Communication Lower Bound (`Q*_ε ≥ 130` Qubits) on Literal `NIST P-521` -/

/-- Approximate `γ₂`-factorization of a real matrix `M` at error `ε` and norm bound `Γ`
(Linial–Shraibman / Cleve–van Dam–Nielsen–Tapp): any `q`-qubit entanglement-assisted quantum
communication protocol with error `ε` yields `ApproxGamma2Fact (boolSignMatrix f) ε (2 ^ (2 * q))`. -/
def ApproxGamma2Fact {X Y : Type*} (M : Matrix X Y ℝ) (ε Γ : ℝ) : Prop :=
  ∃ (D : ℕ) (u : X → Fin D → ℝ) (v : Y → Fin D → ℝ),
    (∀ x, (∑ d : Fin D, u x d ^ 2) ≤ Γ) ∧
    (∀ y, (∑ d : Fin D, v y d ^ 2) ≤ Γ) ∧
    (∀ x y, |(∑ d : Fin D, u x d * v y d) - M x y| ≤ 2 * ε)

/-- **Linial–Shraibman Spectral Lower Bound on `ApproxGamma2Fact`:** -/
theorem approxGamma2_lower_of_hasOpNormLe {X Y : Type*} [Fintype X] [Fintype Y]
    {M : Matrix X Y ℝ} {σ ε Γ : ℝ}
    (hSign : IsSignMatrix M) (hOp : HasOpNormLe M σ) (hΓ : 0 ≤ Γ)
    (hFact : ApproxGamma2Fact M ε Γ) :
    (1 - 2 * ε) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ σ * Γ := by
  rcases hFact with ⟨D, u, v, hu, hv, herr⟩
  have hterm : ∀ x y, (1 - 2 * ε) ≤ (∑ d : Fin D, u x d * v y d) * M x y := by
    intro x y
    have h1 : M x y ^ 2 = 1 := by rcases hSign x y with h | h <;> rw [h] <;> norm_num
    have h2 : |((∑ d : Fin D, u x d * v y d) - M x y) * M x y| ≤ 2 * ε := by
      rw [abs_mul]
      have habs : |M x y| = 1 := by rcases hSign x y with h | h <;> rw [h] <;> norm_num
      rw [habs, mul_one]
      exact herr x y
    have h3 : ((∑ d : Fin D, u x d * v y d) - M x y) * M x y =
        (∑ d : Fin D, u x d * v y d) * M x y - 1 := by
      rw [sub_mul, ← sq, h1]
    rw [h3] at h2
    linarith [(abs_le.mp h2).1]
  have hlo : (1 - 2 * ε) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      ∑ x : X, ∑ y : Y, (∑ d : Fin D, u x d * v y d) * M x y := by
    calc (1 - 2 * ε) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
        = ∑ _x : X, ∑ _y : Y, (1 - 2 * ε) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x : X, ∑ y : Y, (∑ d : Fin D, u x d * v y d) * M x y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
  have hswap : (∑ x : X, ∑ y : Y, (∑ d : Fin D, u x d * v y d) * M x y) =
      ∑ d : Fin D, ∑ x : X, ∑ y : Y, M x y * (u x d * v y d) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => by ring
  have hbilin : ∀ d : Fin D,
      (∑ x : X, ∑ y : Y, M x y * (u x d * v y d)) ≤
        σ * Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2) := by
    intro d
    let w : X → ℝ := fun x => ∑ y : Y, M x y * v y d
    have hw_eq : (∑ x : X, ∑ y : Y, M x y * (u x d * v y d)) = ∑ x : X, u x d * w x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hw_eq]
    have hcs : (∑ x : X, u x d * w x) ^ 2 ≤ (∑ x : X, u x d ^ 2) * (∑ x : X, w x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => u x d) w
    have h1 : ∑ x : X, u x d * w x ≤
        Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ x : X, w x ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
    have h2 : ∑ x : X, w x ^ 2 ≤ σ ^ 2 * ∑ y : Y, v y d ^ 2 := hOp.2 (fun y => v y d)
    have h3 : Real.sqrt (∑ x : X, w x ^ 2) ≤ σ * Real.sqrt (∑ y : Y, v y d ^ 2) := by
      calc Real.sqrt (∑ x : X, w x ^ 2)
          ≤ Real.sqrt (σ ^ 2 * ∑ y : Y, v y d ^ 2) := Real.sqrt_le_sqrt h2
        _ = σ * Real.sqrt (∑ y : Y, v y d ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hOp.1]
    calc ∑ x : X, u x d * w x
        ≤ Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ x : X, w x ^ 2) := h1
      _ ≤ Real.sqrt (∑ x : X, u x d ^ 2) * (σ * Real.sqrt (∑ y : Y, v y d ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = σ * Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2) := by ring
  have hhi : (∑ d : Fin D, ∑ x : X, ∑ y : Y, M x y * (u x d * v y d)) ≤
      σ * Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hsum_le : (∑ d : Fin D, ∑ x : X, ∑ y : Y, M x y * (u x d * v y d)) ≤
        σ * ∑ d : Fin D, Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      linarith [hbilin d]
    have hcsD : (∑ d : Fin D, Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2)) ^ 2 ≤
        (∑ d : Fin D, ∑ x : X, u x d ^ 2) * (∑ d : Fin D, ∑ y : Y, v y d ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun d : Fin D => Real.sqrt (∑ x : X, u x d ^ 2))
        (fun d : Fin D => Real.sqrt (∑ y : Y, v y d ^ 2))
      simpa only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using h
    have hU : ∑ d : Fin D, ∑ x : X, u x d ^ 2 ≤ (Fintype.card X : ℝ) * Γ := by
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ d : Fin D, u x d ^ 2
          ≤ ∑ _x : X, Γ := Finset.sum_le_sum fun x _ => hu x
        _ = (Fintype.card X : ℝ) * Γ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hV : ∑ d : Fin D, ∑ y : Y, v y d ^ 2 ≤ (Fintype.card Y : ℝ) * Γ := by
      rw [Finset.sum_comm]
      calc ∑ y : Y, ∑ d : Fin D, v y d ^ 2
          ≤ ∑ _y : Y, Γ := Finset.sum_le_sum fun y _ => hv y
        _ = (Fintype.card Y : ℝ) * Γ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hD_le : (∑ d : Fin D, Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2)) ≤
        Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      have hprod : (∑ d : Fin D, ∑ x : X, u x d ^ 2) * (∑ d : Fin D, ∑ y : Y, v y d ^ 2) ≤
          Γ ^ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
        have h1 := mul_le_mul hU hV (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)
        linarith [show (Fintype.card X : ℝ) * Γ * ((Fintype.card Y : ℝ) * Γ) =
          Γ ^ 2 * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) by ring]
      have hsq : (∑ d : Fin D, Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2)) ^ 2 ≤
          (Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hcsD.trans hprod
      have hnn1 : 0 ≤ ∑ d : Fin D, Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by positivity
      nlinarith
    calc ∑ d : Fin D, ∑ x : X, ∑ y : Y, M x y * (u x d * v y d)
        ≤ σ * ∑ d : Fin D, Real.sqrt (∑ x : X, u x d ^ 2) * Real.sqrt (∑ y : Y, v y d ^ 2) := hsum_le
      _ ≤ σ * (Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
          mul_le_mul_of_nonneg_left hD_le hOp.1
      _ = σ * Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by ring
  have hcomb : (1 - 2 * ε) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      σ * Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    linarith [hlo, hswap, hhi]
  by_cases hcard0 : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) = 0
  · rw [hcard0, Real.sqrt_zero, mul_zero]; exact mul_nonneg hOp.1 hΓ
  · have hpos : 0 < Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hcard0))
    have hsq : Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) =
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hmul : (1 - 2 * ε) * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
        Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
        σ * Γ * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      rw [mul_assoc, hsq]
      exact hcomb
    exact le_of_mul_le_mul_right hmul hpos

/-- **HEADLINE — Entanglement-Assisted Quantum Communication Floor on Literal `NIST P-521` (`Q*_ε ≥ 130` Qubits):**
Any `1/3`-error `q`-qubit entanglement-assisted quantum communication protocol (yielding
`ApproxGamma2Fact` with norm `2^(2q)`) computing `p521SplitInnerProd` requires **`130 ≤ q`** qubits
(`+66` qubits above `secp256k1`!). -/
theorem p521_entangled_quantum_comm_floor {q : ℕ}
    (hQ : ApproxGamma2Fact (boolSignMatrix p521SplitInnerProd) (1 / 3 : ℝ) ((2 : ℝ) ^ (2 * q))) :
    130 ≤ q := by
  have hIp : ApproxGamma2Fact (ipMatrix 520) (1 / 3 : ℝ) ((2 : ℝ) ^ (2 * q)) := by
    rcases hQ with ⟨D, u, v, hu, hv, herr⟩
    refine ⟨D, fun a => u (shortKey521Equiv a), fun b => v (shortKey521Equiv b),
      fun a => hu (shortKey521Equiv a), fun b => hv (shortKey521Equiv b), fun a b => ?_⟩
    simpa [ipMatrix, boolSignMatrix, Matrix.of_apply, p521SplitInnerProd_equiv] using
      herr (shortKey521Equiv a) (shortKey521Equiv b)
  have hOp : HasOpNormLe (ipMatrix 520) ((2 : ℝ) ^ 260) := by
    have h := ipMatrix_hasOpNormLe 520
    have hsq : Real.sqrt ((2 : ℝ) ^ 520) = (2 : ℝ) ^ 260 := by
      rw [show (520 : ℕ) = 260 * 2 by norm_num, pow_mul]
      exact Real.sqrt_sq (by positivity)
    rwa [hsq] at h
  have hlo := approxGamma2_lower_of_hasOpNormLe (ipMatrix_isSignMatrix 520) hOp (by positivity) hIp
  have hcard : (Fintype.card (Cube 520) : ℝ) = (2 : ℝ) ^ 520 := by
    simp only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard, Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 520)] at hlo
  have hpow520 : (2 : ℝ) ^ 520 = (2 : ℝ) ^ 260 * (2 : ℝ) ^ 260 := by rw [← pow_add]
  have h1 : (2 : ℝ) ^ 260 ≤ 3 * (2 : ℝ) ^ (2 * q) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 260 := by positivity
    nlinarith [hlo, hpow520]
  have h2 : (2 : ℝ) ^ 260 < (2 : ℝ) ^ (2 * q + 2) := by
    have h4 : 3 * (2 : ℝ) ^ (2 * q) < (2 : ℝ) ^ (2 * q + 2) := by
      rw [pow_add]
      have hqpos : (0 : ℝ) < (2 : ℝ) ^ (2 * q) := by positivity
      linarith
    exact lt_of_le_of_lt h1 h4
  have hnat : 260 < 2 * q + 2 := by
    by_contra hge
    have hle : (2 : ℝ) ^ (2 * q + 2) ≤ (2 : ℝ) ^ 260 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith
  omega

end RhoFloor.P521SpaceTimeStreamingCellProbeFloor
