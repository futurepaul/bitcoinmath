module

public import RhoFloor.RangeAvoidance

/-!
# Unconditional `LTF`, Depth-1 `TC⁰`, and Polynomial Threshold Function (`PTF`) Floors on `secp256k1`

In `RhoFloor.RangeAvoidance`, every symmetric function (`Parity`, `MOD_r`, `MOD_3`) and binary
divisibility by `3` collapsed into depth-2 unit-weight `TC⁰`. This module crosses the unbounded
integer-weight threshold border onto Bitcoin's concrete `secp256k1` curve and proves the first
**unconditional lower bounds against arbitrary unbounded-weight Linear Threshold Functions (`LTF`),
depth-1 `TC⁰` circuits (`TC0Circuit _ 1`), separable-coordinate PTFs, `2`-junta sign-interaction
PTFs of arbitrary degree, and ALL degree-`2` Polynomial Threshold Functions (`PTF`)**:

1. **General Farkas / Alternating-Sign & Switch Obstructions (`farkas_threshold_obstruction`,
   `switch_ptf_obstruction`, `additive_switch_obstruction`, `tc0_depth1_eq_LTF`,
   `deg1_ptf_eq_LTF`):**
   * For ANY feature map `φ : α → Fin d → ℤ`, ANY unbounded integer weights `w : Fin d → ℤ`, and
     ANY threshold `θ : ℤ`, a balanced zero-sum signed witness vector `c : Fin m → ℤ` matching the
     target label signs refutes every threshold separator `decide (θ ≤ ∑ i, w i * φ x i)`.
   * Specializes cleanly to 4-point feature switches (`switch_ptf_obstruction`) and arbitrary
     separable functions `P₀(x) + P₁(y)` (`additive_switch_obstruction`).
   * Proves exact equivalence between arbitrary-weight depth-1 `TC⁰` (`TC0Circuit n 1`), arbitrary
     `LTF`s (`evalLTF`), and degree-`≤ 1` `MvPolynomial (Fin n) ℤ` PTFs (`evalPTF`).

2. **Zero-Cost GLV 4-Witness Compressed `secp256k1` Impossibility & Approximate Error Lower Bound
   (`secp256k1_lsb_ptf_requires_sign_x_interaction`, `secp256k1_lsb_not_in_LTF`,
   `secp256k1_lsb_not_in_TC0_depth1`, `secp256k1_lsb_additive_ptf_error_lower_bound`,
   `secp256k1_lsb_TC0_depth1_error_lower_bound`):**
   * Using ONLY `{1, n - 1, lam, n - lam}` (`Secp256k1.glv_on_G`), NO additive-sign PTF
     `decide (θ ≤ P₀(x_bits) + w_sign * y_parity)` (with COMPLETELY UNRESTRICTED `P₀` of degree
     up to `256`!), NO arbitrary-weight 257-bit `LTF`, and NO `TC0Circuit 257 1` computes
     `secp256k1` private-key `lsb(k)`.
   * For **approximate** additive-sign PTFs and depth-1 `TC⁰` circuits, proves the exact
     unconditional error lower bound `min secpNegationEvenClass.card secpNegationOddClass.card ≤ err`
     (with `1 ≤ err` from `{1, lam}` alone, later upgraded to `123 ≤ err` via verified witnesses).

3. **Purely Algebraic GLV Endomorphism & Exact 255-of-256 Bit Dichotomy on Uncompressed 513-Bit
   and Compressed 257-Bit `secp256k1` (`pt_glv`, `secp256k1_uncompressed_lsb_requires_xy_interaction`,
   `secp256k1_uncompressed_lsb_not_in_LTF`, `secp256k1_uncompressed_lsb_not_in_TC0_depth1`,
   `secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction`,
   `secp256k1_all_bits_ne_one_uncompressed_not_in_TC0_depth1`,
   `secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction`,
   `secp256k1_all_bits_ne_one_compressed_not_in_TC0_depth1`,
   `secp256k1_bit1_negation_invariant`, `secp256k1_bit1_computable_by_x_only_ptf`):**
   * Proves algebraically that `φ(x, y) = (β·x, y)` is an `AddMonoidHom` on `secp256k1`, hence
     `ptY ((lam * k) % n) = ptY k` for EVERY `k ∈ 1..n-1` with zero scalar multiplication.
   * For **every** private-key bit `j : Fin 256` with `j.val ≠ 1` (255 out of 256 bits!), 18 pure
     scalars yield GLV-negation rectangles refuting ALL uncompressed 513-bit separable-`(x, y)`
     PTFs `P_x(x) + P_y(y)`, ALL 513-bit `LTF`/`TC0Circuit 513 1`, ALL compressed additive-sign
     PTFs, and ALL 257-bit `LTF`/`TC0Circuit 257 1`.
   * Proves exact sharpness at the unique exception `j = 1`: since `Secp256k1.n ≡ 1 (mod 4)`,
     `bit_1(n - k) = bit_1(k)` for EVERY `k ∈ Icc 1 (n - 1)`, so `bit_1(k)` IS computable by an
     `x`-only function `P₀(x_bits)` with zero `y`-interaction!

4. **General PTF Discrete Derivative & Degree-Reduction Theorem (`polyDiffLast`,
   `general_derivative_sign_separation`, `ptf_derivative_sign_separation`):**
   * Any degree-`d` (`d ≥ 1`) PTF `P : MvPolynomial (Fin 257) ℤ` computing `secp256k1` `lsb(k)`
     induces a degree-`(d - 1)` `x`-only PTF `ΔP := polyDiffLast P : MvPolynomial (Fin 256) ℤ`
     strictly sign-separating `signFlipLabel k := (y_parity(k) == lsb(k))` across `Icc 1 (n - 1)`.

5. **Kernel-Verified 258-Point Farkas Certificate: Unconditional Degree-2 PTF Impossibility
   (`deg(P) ≥ 3`), Support-`≥ 3` Sign-Interaction Floor, and `≥ 123` Error Floor
   (`secp256k1_lsb_ptf_no_linear_sign_interaction`, `secp256k1_lsb_not_in_deg2_PTF`,
   `secp256k1_lsb_ptf_degree_ge_3`, `secp256k1_lsb_ptf_no_one_x_interaction`,
   `secp256k1_lsb_ptf_no_two_x_interaction`, `secp256k1_lsb_ptf_sign_interaction_support_ge_3`,
   `secp256k1_lsb_additive_ptf_error_ge_123`):**
   * Kernel-verifies 258 concrete `secp256k1` multiples `k • G` (`1 ≤ k < 1024`) via
     `Secp256k1.jacSMul 10` together with an exact positive integer Farkas vector refuting EVERY
     `256`-variable linear sign-flip derivative `ΔP(x) = w₀ + ∑ w_i x_i`.
   * Consequently, NO degree-`≤ 2` `MvPolynomial (Fin 257) ℤ` PTF (all `33,154` monomials,
     arbitrary unbounded integer weights!) — nor even any `P₀(x) + b_256 * (w₀ + ∑ w_i x_i)` with
     arbitrary degree-`256` `P₀(x)` — computes `secp256k1` `lsb(k)` (`3 ≤ P.totalDegree`).
   * The first 25 verified points simultaneously kill EVERY `2`-junta derivative `ΔP(x) = g(x_a, x_b)`,
     forcing every PTF of **arbitrary degree `d ≤ 257`** to have `y_par`-interaction support on at
     least `3` distinct `x`-bits.

6. **Sharpness / Non-Vacuity Witness (`glv_four_points_separable_by_deg2_ptf`):**
   * Constructs an explicit degree-2 PTF `1 - 2·x₀ - 2·b₂₅₆ + 4·x₀·b₂₅₆` (both in additive-interaction
     form and as a genuine `MvPolynomial (Fin 257) ℤ` of `totalDegree ≤ 2`) that cleanly separates
     all four GLV points `{1, n - 1, lam, n - lam}`, proving the 4-witness obstruction is sharp for
     additive-sign PTFs and explaining constructively why multi-point witness sets are needed for
     higher-order interactions.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 600

namespace RhoFloor.PTFFloor

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.RangeAvoidance

/-! ## 1. General Farkas / Alternating-Sign & Switch Obstructions for Threshold Functions -/

/-- Embed a Boolean into `{0, 1} ⊆ ℤ`. -/
def boolToInt (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Evaluate an arbitrary-weight linear threshold function over a feature map `φ : α → Fin d → ℤ`:
outputs `true` iff `θ ≤ ∑ i : Fin d, w i * φ x i`. -/
def evalFeatureLTF {α : Type*} {d : ℕ} (φ : α → Fin d → ℤ) (w : Fin d → ℤ) (θ : ℤ) (x : α) :
    Bool :=
  decide (θ ≤ ∑ i : Fin d, w i * φ x i)

/-- Evaluate an arbitrary-weight Boolean Linear Threshold Function (`LTF`) on `Fin n → Bool`. -/
def evalLTF {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : Fin n → Bool) : Bool :=
  decide (θ ≤ ∑ i : Fin n, if x i then w i else 0)

/-- Evaluate an arbitrary-weight Polynomial Threshold Function (`PTF`) defined by a multivariate
integer polynomial `P : MvPolynomial (Fin n) ℤ` and threshold `θ : ℤ` on `{0, 1}^n`. -/
noncomputable def evalPTF {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (θ : ℤ) (x : Fin n → Bool) : Bool :=
  decide (θ ≤ P.eval (fun i => boolToInt (x i)))

theorem evalLTF_eq_evalFeatureLTF {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : Fin n → Bool) :
    evalLTF w θ x = evalFeatureLTF (fun z i => boolToInt (z i)) w θ x := by
  unfold evalLTF evalFeatureLTF
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (θ ≤ ·) ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  cases x i <;> simp [boolToInt]

/-- **General Farkas / Alternating-Sign Obstruction for Threshold Functions:**
For ANY feature map `φ : α → Fin d → ℤ`, ANY unbounded integer weights `w : Fin d → ℤ`, and ANY
threshold `θ : ℤ`: if witness points `x : Fin m → α` with target labels `y : Fin m → Bool` admit
signed integer weights `c : Fin m → ℤ` satisfying
* `∀ i : Fin d, ∑ j : Fin m, c j * φ (x j) i = 0` (balanced on every feature coordinate),
* `∑ j : Fin m, c j = 0` (balanced total weight),
* `∀ j : Fin m, (y j = true → 0 ≤ c j) ∧ (y j = false → c j ≤ 0)` (label-aligned signs), and
* `∃ j : Fin m, c j ≠ 0` (nontrivial certificate),

then NO threshold function `evalFeatureLTF φ w θ` can agree with `y` on all witness points! -/
theorem farkas_threshold_obstruction {α : Type*} {d m : ℕ}
    (φ : α → Fin d → ℤ) (w : Fin d → ℤ) (θ : ℤ)
    (x : Fin m → α) (y : Fin m → Bool) (c : Fin m → ℤ)
    (hbal : ∀ i : Fin d, ∑ j : Fin m, c j * φ (x j) i = 0)
    (hsum0 : ∑ j : Fin m, c j = 0)
    (hsign : ∀ j : Fin m, (y j = true → 0 ≤ c j) ∧ (y j = false → c j ≤ 0))
    (hne : ∃ j : Fin m, c j ≠ 0) :
    ¬ ∀ j : Fin m, evalFeatureLTF φ w θ (x j) = y j := by
  intro hagree
  -- First find a witness index `j₁` with `c j₁ < 0` (hence `y j₁ = false`).
  have hex_neg : ∃ j₁ : Fin m, c j₁ < 0 := by
    by_contra hno
    push Not at hno
    rcases hne with ⟨j₀, hj₀⟩
    have hj₀_pos : 0 < c j₀ := lt_of_le_of_ne (hno j₀) hj₀.symm
    have hsum_pos : 0 < ∑ j : Fin m, c j :=
      Finset.sum_pos' (fun j _ => hno j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
    omega
  rcases hex_neg with ⟨j₁, hj₁_neg⟩
  -- Define the margin `M j := (∑ i, w i * φ (x j) i) - θ`.
  let M : Fin m → ℤ := fun j => (∑ i : Fin d, w i * φ (x j) i) - θ
  -- Every term `c j * M j` is non-negative, and `c j₁ * M j₁` is strictly positive!
  have hterm_nonneg : ∀ j : Fin m, 0 ≤ c j * M j := by
    intro j
    have hj := hagree j
    unfold evalFeatureLTF at hj
    cases hyj : y j with
    | true =>
        rw [hyj] at hj
        have hge : θ ≤ ∑ i : Fin d, w i * φ (x j) i := of_decide_eq_true hj
        have hc : 0 ≤ c j := (hsign j).1 hyj
        exact mul_nonneg hc (by dsimp [M]; omega)
    | false =>
        rw [hyj] at hj
        have hlt : ¬ (θ ≤ ∑ i : Fin d, w i * φ (x j) i) := of_decide_eq_false hj
        have hc : c j ≤ 0 := (hsign j).2 hyj
        exact mul_nonneg_of_nonpos_of_nonpos hc (by dsimp [M]; omega)
  have hj₁_false : y j₁ = false := by
    cases hy₁ : y j₁ with
    | false => rfl
    | true =>
        have hge : 0 ≤ c j₁ := (hsign j₁).1 hy₁
        omega
  have hj₁_pos : 0 < c j₁ * M j₁ := by
    have hj := hagree j₁
    unfold evalFeatureLTF at hj
    rw [hj₁_false] at hj
    have hlt : ¬ (θ ≤ ∑ i : Fin d, w i * φ (x j₁) i) := of_decide_eq_false hj
    exact mul_pos_of_neg_of_neg hj₁_neg (by dsimp [M]; omega)
  have hpos : 0 < ∑ j : Fin m, c j * M j :=
    Finset.sum_pos' (fun j _ => hterm_nonneg j) ⟨j₁, Finset.mem_univ j₁, hj₁_pos⟩
  -- Yet algebraically `∑ j, c j * M j = (∑ i, w i * ∑ j, c j * φ (x j) i) - θ * ∑ j, c j = 0`!
  have hzero : (∑ j : Fin m, c j * M j) = 0 := by
    have hexp : (∑ j : Fin m, c j * M j) =
        (∑ j : Fin m, c j * ∑ i : Fin d, w i * φ (x j) i) - ∑ j : Fin m, c j * θ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [M]; ring
    rw [hexp]
    have h1 : (∑ j : Fin m, c j * ∑ i : Fin d, w i * φ (x j) i) =
        ∑ i : Fin d, w i * ∑ j : Fin m, c j * φ (x j) i := by
      calc (∑ j : Fin m, c j * ∑ i : Fin d, w i * φ (x j) i)
          = ∑ j : Fin m, ∑ i : Fin d, w i * (c j * φ (x j) i) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin d, ∑ j : Fin m, w i * (c j * φ (x j) i) := Finset.sum_comm
        _ = ∑ i : Fin d, w i * ∑ j : Fin m, c j * φ (x j) i := by
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have h2 : (∑ j : Fin m, c j * θ) = (∑ j : Fin m, c j) * θ := (Finset.sum_mul _ _ _).symm
    rw [h1, h2, hsum0, zero_mul, sub_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [hbal i, mul_zero]
  omega

/-- **4-Point Switch / XOR Obstruction for Arbitrary Feature Threshold Functions:**
If four points `x₁, x₁', x₂, x₂'` satisfy `φ x₁ i + φ x₂' i = φ x₁' i + φ x₂ i` on every
coordinate `i : Fin d`, then NO threshold function `evalFeatureLTF φ w θ` can assign them the
alternating labels `(true, false, false, true)`. -/
theorem switch_ptf_obstruction {α : Type*} {d : ℕ}
    (φ : α → Fin d → ℤ) (w : Fin d → ℤ) (θ : ℤ)
    (x₁ x₁' x₂ x₂' : α)
    (hbal : ∀ i : Fin d, φ x₁ i + φ x₂' i = φ x₁' i + φ x₂ i) :
    ¬ (evalFeatureLTF φ w θ x₁ = true ∧
       evalFeatureLTF φ w θ x₁' = false ∧
       evalFeatureLTF φ w θ x₂ = false ∧
       evalFeatureLTF φ w θ x₂' = true) := by
  intro ⟨h1, h2, h3, h4⟩
  let xs : Fin 4 → α := ![x₁, x₁', x₂, x₂']
  let ys : Fin 4 → Bool := ![true, false, false, true]
  let cs : Fin 4 → ℤ := ![1, -1, -1, 1]
  refine farkas_threshold_obstruction φ w θ xs ys cs ?_ ?_ ?_ ⟨0, by decide⟩ ?_
  · intro i
    have hi := hbal i
    simp [Fin.sum_univ_four, xs, cs]
    omega
  · simp [Fin.sum_univ_four, cs]
  · intro j
    fin_cases j <;> simp [ys, cs]
  · intro j
    fin_cases j
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- **Additive-Component Switch Obstruction (`P₀(x) + P₁(y)`):**
For ANY unrestricted integer functions `P₀ P₁ : α → ℤ` and threshold `θ : ℤ`, if four points form
a rectangle where `P₀` agrees on `(x₁, x₁')` and on `(x₂, x₂')` while `P₁` agrees on `(x₁, x₂)`
and on `(x₁', x₂')`, then `decide (θ ≤ P₀ x + P₁ x)` cannot assign alternating labels
`(true, false, false, true)`. -/
theorem additive_switch_obstruction {α : Type*}
    (P₀ P₁ : α → ℤ) (θ : ℤ) (x₁ x₁' x₂ x₂' : α)
    (h₀ : P₀ x₁ = P₀ x₁' ∧ P₀ x₂ = P₀ x₂')
    (h₁ : P₁ x₁ = P₁ x₂ ∧ P₁ x₁' = P₁ x₂') :
    ¬ (decide (θ ≤ P₀ x₁ + P₁ x₁) = true ∧
       decide (θ ≤ P₀ x₁' + P₁ x₁') = false ∧
       decide (θ ≤ P₀ x₂ + P₁ x₂) = false ∧
       decide (θ ≤ P₀ x₂' + P₁ x₂') = true) := by
  let φ : α → Fin 2 → ℤ := fun x i => if i = 0 then P₀ x else P₁ x
  let w : Fin 2 → ℤ := fun _ => 1
  have hev : ∀ x : α, evalFeatureLTF φ w θ x = decide (θ ≤ P₀ x + P₁ x) := by
    intro x
    simp [evalFeatureLTF, φ, w, Fin.sum_univ_two]
  have hbal : ∀ i : Fin 2, φ x₁ i + φ x₂' i = φ x₁' i + φ x₂ i := by
    intro i
    fin_cases i <;> simp [φ] <;> omega
  simpa only [hev] using switch_ptf_obstruction φ w θ x₁ x₁' x₂ x₂' hbal

/-! ### Exact Equivalence of Depth-1 `TC⁰`, `LTF`, and Degree-`1` `PTF` -/

private theorem weightedSum_base_linear {n : ℕ} (ws : List (Fin (2 * n + 2) × ℤ)) :
    ∃ (w : Fin n → ℤ) (c : ℤ),
      ∀ x : Fin n → Bool,
        weightedSum ws (TC0DAG.base.evalWire x) = c + ∑ i : Fin n, if x i then w i else 0 := by
  induction ws with
  | nil =>
      refine ⟨fun _ => 0, 0, fun x => ?_⟩
      simp [weightedSum]
  | cons hd rest ih =>
      rcases hd with ⟨wire, wt⟩
      rcases ih with ⟨w, c, hw⟩
      have hhead : ∀ x : Fin n → Bool,
          weightedSum ((wire, wt) :: rest) (TC0DAG.base.evalWire x) =
            (if TC0DAG.base.evalWire x wire then wt else 0) +
              weightedSum rest (TC0DAG.base.evalWire x) := fun x => by
        simp [weightedSum]
      by_cases h1 : wire.val < n
      · let j : Fin n := ⟨wire.val, h1⟩
        refine ⟨fun i => w i + if i = j then wt else 0, c, fun x => ?_⟩
        rw [hhead x, hw x]
        have hwire : TC0DAG.base.evalWire x wire = x j := by
          simp [TC0DAG.evalWire, h1, j]
        rw [hwire]
        have hsum :
            (∑ i : Fin n, if x i then w i + (if i = j then wt else 0) else 0) =
              (∑ i : Fin n, if x i then w i else 0) + (if x j then wt else 0) := by
          have hsplit :
              (∑ i : Fin n, if x i then w i + (if i = j then wt else 0) else 0) =
                (∑ i : Fin n, if x i then w i else 0) +
                  ∑ i : Fin n, if i = j then (if x j then wt else 0) else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hij : i = j
            · subst hij; cases x j <;> simp
            · cases x i <;> simp [hij]
          rw [hsplit, Finset.sum_ite_eq' Finset.univ j]
          simp
        rw [hsum]; ring
      · by_cases h2 : wire.val < 2 * n
        · let j : Fin n := ⟨wire.val - n, by omega⟩
          refine ⟨fun i => w i + if i = j then -wt else 0, c + wt, fun x => ?_⟩
          rw [hhead x, hw x]
          have hwire : TC0DAG.base.evalWire x wire = !(x j) := by
            simp [TC0DAG.evalWire, h1, h2, j]
          rw [hwire]
          have hsum :
              (∑ i : Fin n, if x i then w i + (if i = j then -wt else 0) else 0) =
                (∑ i : Fin n, if x i then w i else 0) + (if x j then -wt else 0) := by
            have hsplit :
                (∑ i : Fin n, if x i then w i + (if i = j then -wt else 0) else 0) =
                  (∑ i : Fin n, if x i then w i else 0) +
                    ∑ i : Fin n, if i = j then (if x j then -wt else 0) else 0 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hij : i = j
              · subst hij; cases x j <;> simp
              · cases x i <;> simp [hij]
            rw [hsplit, Finset.sum_ite_eq' Finset.univ j]
            simp
          rw [hsum]
          cases x j <;> simp <;> ring
        · by_cases h3 : wire.val = 2 * n
          · refine ⟨w, c, fun x => ?_⟩
            rw [hhead x, hw x]
            have hwire : TC0DAG.base.evalWire x wire = false := by
              simp only [TC0DAG.evalWire, h1, h2, ↓reduceDIte]
              simp [h3]
            rw [hwire]; simp
          · refine ⟨w, c + wt, fun x => ?_⟩
            rw [hhead x, hw x]
            have hwire : TC0DAG.base.evalWire x wire = true := by
              simp only [TC0DAG.evalWire, h1, h2, ↓reduceDIte]
              simp [h3]
            rw [hwire]; simp; ring

/-- **Depth-1 `TC⁰` = Arbitrary-Weight `LTF`:**
Every depth-1 `TC⁰` circuit `C : TC0Circuit n 1` (with arbitrary unbounded integer weights and
arbitrary base-wire list containing literals, negated literals, constants, and duplicates) is
functionally identical to a standard Boolean linear threshold function `evalLTF w θ`. -/
theorem tc0_depth1_eq_LTF {n : ℕ} (C : TC0Circuit n 1) :
    ∃ (w : Fin n → ℤ) (θ : ℤ), ∀ x : Fin n → Bool, C.eval x = evalLTF w θ x := by
  cases C with
  | layer prev L =>
      cases prev with
      | base =>
          obtain ⟨w, c, hlin⟩ := weightedSum_base_linear (L.inputs 0)
          refine ⟨w, L.threshold 0 - c, fun x => ?_⟩
          change decide (L.threshold 0 ≤ weightedSum (L.inputs 0) (TC0DAG.base.evalWire x)) =
            decide (L.threshold 0 - c ≤ ∑ i : Fin n, if x i then w i else 0)
          rw [hlin x]
          exact decide_eq_decide.mpr (by omega)

/-- Any integer multivariate polynomial `P : MvPolynomial (Fin n) ℤ` of total degree `≤ 1` is an
affine linear function on `{0, 1}^n`: `P(x) = c + ∑ i, if x i then w i else 0`. -/
theorem deg1_mvPoly_affine {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (hdeg : P.totalDegree ≤ 1) :
    ∃ (w : Fin n → ℤ) (c : ℤ),
      ∀ x : Fin n → Bool,
        P.eval (fun i => boolToInt (x i)) = c + ∑ i : Fin n, if x i then w i else 0 := by
  let c : ℤ := P.coeff 0
  let w : Fin n → ℤ := fun i => P.coeff (Finsupp.single i 1)
  have hP : P = MvPolynomial.C c + ∑ i : Fin n, MvPolynomial.C (w i) * MvPolynomial.X i := by
    ext s
    have hadd : (MvPolynomial.C c + ∑ i : Fin n, MvPolynomial.C (w i) * MvPolynomial.X i).coeff s =
        (MvPolynomial.C c).coeff s +
          (∑ i : Fin n, MvPolynomial.C (w i) * MvPolynomial.X i).coeff s := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [hadd, MvPolynomial.coeff_sum, MvPolynomial.coeff_C]
    have hsum_coeff :
        (∑ i : Fin n, (MvPolynomial.C (w i) * MvPolynomial.X i).coeff s) =
          ∑ i : Fin n, if Finsupp.single i 1 = s then w i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    rw [hsum_coeff]
    by_cases hs0 : s = 0
    · subst hs0
      have hne : ∀ i : Fin n, Finsupp.single i (1 : ℕ) ≠ (0 : Fin n →₀ ℕ) := fun i =>
        Finsupp.single_ne_zero.mpr (by decide)
      simp [c, hne]
    · by_cases hsing : ∃ j : Fin n, s = Finsupp.single j 1
      · rcases hsing with ⟨j, rfl⟩
        have h0ne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single j 1 :=
          (Finsupp.single_ne_zero.mpr (by decide)).symm
        simp only [h0ne, ↓reduceIte, zero_add]
        have hsum_j :
            (∑ i : Fin n, if Finsupp.single i (1 : ℕ) = Finsupp.single j 1 then w i else 0) =
              w j := by
          have heq :
              (∑ i : Fin n, if Finsupp.single i (1 : ℕ) = Finsupp.single j 1 then w i else 0) =
                ∑ i : Fin n, if i = j then w j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hij : i = j
            · subst hij; simp
            · have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun h => by
                have := congrArg (fun f : Fin n →₀ ℕ => f i) h
                simp [hij] at this
              simp [hij, hne]
          rw [heq, Finset.sum_ite_eq' Finset.univ j]
          simp
        rw [hsum_j]
      · push Not at hsing
        have h0ne : (0 : Fin n →₀ ℕ) ≠ s := Ne.symm hs0
        have hne_all : ∀ i : Fin n, Finsupp.single i (1 : ℕ) ≠ s := fun i h => hsing i h.symm
        simp only [h0ne, ↓reduceIte, hne_all, Finset.sum_const_zero, add_zero]
        -- Must show `s ∉ P.support` because `s.sum (fun _ k => k) ≥ 2 > 1 ≥ P.totalDegree`.
        by_contra hcoeff_ne
        have hs_mem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
        have hle1 : s.sum (fun _ k => k) ≤ 1 :=
          le_trans (MvPolynomial.le_totalDegree hs_mem) hdeg
        have hpos : 0 < s.sum (fun _ k => k) := by
          have hsupp_ne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs0
          rcases hsupp_ne with ⟨j, hj⟩
          have hjpos : 0 < s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          have hle : s j ≤ s.sum (fun _ k => k) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
          omega
        have heq1 : s.sum (fun _ k => k) = 1 := by omega
        have hsupp_ne : s.support.Nonempty := Finsupp.support_nonempty_iff.mpr hs0
        rcases hsupp_ne with ⟨j, hj⟩
        have hj_pos : 0 < s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hj_le : s j ≤ s.sum (fun _ k => k) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        have hj_eq : s j = 1 := by omega
        have hother : ∀ i : Fin n, i ≠ j → s i = 0 := by
          intro i hij
          by_contra hi0
          have hi_mem : i ∈ s.support := Finsupp.mem_support_iff.mpr hi0
          have hpair : s i + s j ≤ s.sum (fun _ k => k) := by
            have hsub : ({i, j} : Finset (Fin n)) ⊆ s.support := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hsum_le : (∑ a ∈ ({i, j} : Finset (Fin n)), s a) ≤ s.sum (fun _ k => k) :=
              Finset.sum_le_sum_of_subset (f := fun a => s a) hsub
            rwa [Finset.sum_pair hij] at hsum_le
          omega
        have hs_eq : s = Finsupp.single j 1 := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [hj_eq]
          · simp [Finsupp.single_eq_of_ne hij, hother i hij]
        exact hsing j hs_eq
  refine ⟨w, c, fun x => ?_⟩
  conv_lhs => rw [hP]
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [boolToInt]

/-- **Degree-`1` `PTF` = Arbitrary-Weight `LTF`:**
Every degree-`≤ 1` `MvPolynomial (Fin n) ℤ` PTF is functionally identical to an `evalLTF w θ'`. -/
theorem deg1_ptf_eq_LTF {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (hdeg : P.totalDegree ≤ 1) (θ : ℤ) :
    ∃ (w : Fin n → ℤ) (θ' : ℤ), ∀ x : Fin n → Bool, evalPTF P θ x = evalLTF w θ' x := by
  obtain ⟨w, c, hlin⟩ := deg1_mvPoly_affine P hdeg
  refine ⟨w, θ - c, fun x => ?_⟩
  unfold evalPTF evalLTF
  rw [hlin x]
  exact decide_eq_decide.mpr (by omega)

/-! ## 2. Zero-Cost GLV 4-Witness Compressed `secp256k1` `LTF`, Depth-1 `TC⁰`, and Error Floors -/

/-- The 256 `x`-coordinate bits of the compressed `secp256k1` public key for scalar `k`. -/
noncomputable def compressedXBits (k : ℕ) : Fin 256 → Bool :=
  fun i => encodeCompressedSecp k i.castSucc

/-- The `y`-parity sign bit (bit `256`) of the compressed `secp256k1` public key for scalar `k`. -/
noncomputable def compressedSignBit (k : ℕ) : Bool :=
  encodeCompressedSecp k ⟨256, by decide⟩

theorem compressedXBits_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    compressedXBits (Secp256k1.n - k) = compressedXBits k := by
  funext i
  unfold compressedXBits
  rw [encodeCompressedSecp_neg hk1 hkn]
  have hne : i.castSucc ≠ ⟨256, by decide⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc] at hv
    omega
  exact ite_eq_right_iff.mpr fun h => absurd h hne

theorem compressedSignBit_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    compressedSignBit (Secp256k1.n - k) = !(compressedSignBit k) := by
  unfold compressedSignBit
  rw [encodeCompressedSecp_neg hk1 hkn]
  simp

private theorem ptY_one_eq : ptY 1 = (Secp256k1.Gy : ZMod Secp256k1.p) := by
  unfold ptY
  rw [one_nsmul]
  rfl

private theorem ptY_lam_eq : ptY Secp256k1.lam = (Secp256k1.Gy : ZMod Secp256k1.p) := by
  unfold ptY
  rw [Secp256k1.glv_on_G]
  rfl

private theorem compressedSignBit_one : compressedSignBit 1 = false := by
  unfold compressedSignBit encodeCompressedSecp
  simp only [lt_self_iff_false, ↓reduceIte, ptY_one_eq]
  have hGy_lt : Secp256k1.Gy < Secp256k1.p := by decide
  rw [ZMod.val_natCast_of_lt hGy_lt]
  decide

private theorem compressedSignBit_lam : compressedSignBit Secp256k1.lam = false := by
  unfold compressedSignBit encodeCompressedSecp
  simp only [lt_self_iff_false, ↓reduceIte, ptY_lam_eq]
  have hGy_lt : Secp256k1.Gy < Secp256k1.p := by decide
  rw [ZMod.val_natCast_of_lt hGy_lt]
  decide

/-- **Unconditional Compressed `secp256k1` Additive-Sign PTF Impossibility
(`secp256k1_lsb_ptf_requires_sign_x_interaction`):**
For ANY *completely unrestricted* integer function `P₀ : (Fin 256 → Bool) → ℤ` of ALL 256
`x`-coordinate bits (arbitrary degree up to `256`!) and ANY unbounded `w_sign θ : ℤ`, the
additive-sign threshold function `decide (θ ≤ P₀(x_bits) + w_sign * y_parity)` CANNOT compute
Bitcoin's `secp256k1` private-key `lsb(k)` on `Icc 1 (n - 1)`. Proved at zero scalar-multiplication
cost from the GLV 4-witness set `{1, n - 1, lam, n - lam}` via `additive_switch_obstruction`. -/
theorem secp256k1_lsb_ptf_requires_sign_x_interaction
    (P₀ : (Fin 256 → Bool) → ℤ) (w_sign θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P₀ (fun i : Fin 256 => encodeCompressedSecp k i.castSucc) +
        (if encodeCompressedSecp k ⟨256, by decide⟩ then w_sign else 0)) =
      decide (k % 2 = 1) := by
  intro hcomp
  let f₀ : ℕ → ℤ := fun k => P₀ (compressedXBits k)
  let f₁ : ℕ → ℤ := fun k => if compressedSignBit k then w_sign else 0
  have h1_mem : 1 ∈ Finset.Icc 1 (Secp256k1.n - 1) := Finset.mem_Icc.mpr (by decide)
  have hn1_mem : Secp256k1.n - 1 ∈ Finset.Icc 1 (Secp256k1.n - 1) := Finset.mem_Icc.mpr (by decide)
  have hlam_mem : Secp256k1.lam ∈ Finset.Icc 1 (Secp256k1.n - 1) := Finset.mem_Icc.mpr (by decide)
  have hnlam_mem : Secp256k1.n - Secp256k1.lam ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
    Finset.mem_Icc.mpr (by decide)
  have hx1 : f₀ 1 = f₀ (Secp256k1.n - 1) := by
    dsimp [f₀]; rw [compressedXBits_neg (by decide) (by decide)]
  have hxlam : f₀ Secp256k1.lam = f₀ (Secp256k1.n - Secp256k1.lam) := by
    dsimp [f₀]; rw [compressedXBits_neg (by decide) (by decide)]
  have hs_pos : f₁ 1 = f₁ Secp256k1.lam := by
    dsimp [f₁]; rw [compressedSignBit_one, compressedSignBit_lam]
  have hs_neg : f₁ (Secp256k1.n - 1) = f₁ (Secp256k1.n - Secp256k1.lam) := by
    dsimp [f₁]
    rw [compressedSignBit_neg (by decide) (by decide),
      compressedSignBit_neg (by decide) (by decide),
      compressedSignBit_one, compressedSignBit_lam]
  refine additive_switch_obstruction f₀ f₁ θ 1 (Secp256k1.n - 1) Secp256k1.lam
    (Secp256k1.n - Secp256k1.lam) ⟨hx1, hxlam⟩ ⟨hs_pos, hs_neg⟩ ⟨?_, ?_, ?_, ?_⟩
  · exact hcomp 1 h1_mem
  · have h := hcomp (Secp256k1.n - 1) hn1_mem
    have hlsb : decide ((Secp256k1.n - 1) % 2 = 1) = false := by decide
    rw [hlsb] at h
    exact h
  · have h := hcomp Secp256k1.lam hlam_mem
    have hlsb : decide (Secp256k1.lam % 2 = 1) = false := by decide
    rw [hlsb] at h
    exact h
  · have h := hcomp (Secp256k1.n - Secp256k1.lam) hnlam_mem
    have hlsb : decide ((Secp256k1.n - Secp256k1.lam) % 2 = 1) = true := by decide
    rw [hlsb] at h
    exact h

/-- **Unconditional Compressed `secp256k1` `LTF` Impossibility (`secp256k1_lsb_not_in_LTF`):**
NO arbitrary unbounded-weight 257-bit linear threshold function `(w : Fin 257 → ℤ, θ : ℤ)` computes
`secp256k1` private-key `lsb(k)` on compressed public keys `Icc 1 (n - 1)`. -/
theorem secp256k1_lsb_not_in_LTF (w : Fin 257 → ℤ) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalLTF w θ (encodeCompressedSecp k) = decide (k % 2 = 1) := by
  intro hcomp
  refine secp256k1_lsb_ptf_requires_sign_x_interaction
    (fun xb => ∑ i : Fin 256, if xb i then w i.castSucc else 0)
    (w ⟨256, by decide⟩) θ ?_
  intro k hk
  have h := hcomp k hk
  unfold evalLTF at h
  rw [Fin.sum_univ_castSucc] at h
  exact h

/-- **Unconditional Compressed `secp256k1` Depth-1 `TC⁰` Impossibility
(`secp256k1_lsb_not_in_TC0_depth1`):**
NO depth-1 `TC⁰` circuit `C : TC0Circuit 257 1` (arbitrary unbounded integer weights, arbitrary
weighted input list!) computes `secp256k1` private-key `lsb(k)` on `Icc 1 (n - 1)`. -/
theorem secp256k1_lsb_not_in_TC0_depth1 (C : TC0Circuit 257 1) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      C.eval (encodeCompressedSecp k) = decide (k % 2 = 1) := by
  intro hcomp
  obtain ⟨w, θ, hLTF⟩ := tc0_depth1_eq_LTF C
  refine secp256k1_lsb_not_in_LTF w θ fun k hk => ?_
  rw [← hLTF (encodeCompressedSecp k), hcomp k hk]

/-! ### Exact Approximate Error Lower Bound for Additive-Sign PTFs & Depth-1 `TC⁰` -/

/-- Lower-half scalars `k ∈ Icc 1 ((n - 1) / 2)` whose negation pair `{k, n - k}` has even `y`
aligned with odd scalar `k` (`k % 2 = 1 ↔ (ptY k).val % 2 = 0`), forcing at least one error on
`{k, n - k}` whenever `0 ≤ w_sign`. -/
noncomputable def secpNegationEvenClass : Finset ℕ :=
  (Finset.Icc 1 ((Secp256k1.n - 1) / 2)).filter
    (fun k => k % 2 = 1 ↔ (ptY k).val % 2 = 0)

/-- Lower-half scalars `k ∈ Icc 1 ((n - 1) / 2)` whose negation pair `{k, n - k}` has odd `y`
aligned with odd scalar `k` (`k % 2 = 1 ↔ (ptY k).val % 2 = 1`), forcing at least one error on
`{k, n - k}` whenever `w_sign ≤ 0`. -/
noncomputable def secpNegationOddClass : Finset ℕ :=
  (Finset.Icc 1 ((Secp256k1.n - 1) / 2)).filter
    (fun k => k % 2 = 1 ↔ (ptY k).val % 2 = 1)

/-- **Zero-Cost Non-Vacuity of Both Negation Parity Classes (`one_le_min_negation_classes`):**
`1 ∈ secpNegationEvenClass` and `Secp256k1.lam ∈ secpNegationOddClass`, so unconditionally
`1 ≤ min secpNegationEvenClass.card secpNegationOddClass.card`. -/
theorem one_le_min_negation_classes :
    1 ≤ min secpNegationEvenClass.card secpNegationOddClass.card := by
  have h1 : 1 ∈ secpNegationEvenClass := by
    rw [secpNegationEvenClass, Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr (by decide), ?_⟩
    rw [ptY_one_eq, ZMod.val_natCast_of_lt (by decide : Secp256k1.Gy < Secp256k1.p)]
    decide
  have hlam : Secp256k1.lam ∈ secpNegationOddClass := by
    rw [secpNegationOddClass, Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr (by decide), ?_⟩
    rw [ptY_lam_eq, ZMod.val_natCast_of_lt (by decide : Secp256k1.Gy < Secp256k1.p)]
    decide
  exact le_min (Finset.card_pos.mpr ⟨1, h1⟩) (Finset.card_pos.mpr ⟨Secp256k1.lam, hlam⟩)

/-- **Exact Unconditional Approximate Error Lower Bound for Additive-Sign PTFs
(`secp256k1_lsb_additive_ptf_error_lower_bound`):**
For ANY unrestricted `P₀ : (Fin 256 → Bool) → ℤ` and ANY unbounded `w_sign θ : ℤ`, the number of
errors on `Icc 1 (n - 1)` is at least `min secpNegationEvenClass.card secpNegationOddClass.card`
(and in particular `≥ 1` unconditionally by `one_le_min_negation_classes`, and `≥ 123` by
`secp256k1_lsb_additive_ptf_error_ge_123` below). -/
theorem secp256k1_lsb_additive_ptf_error_lower_bound
    (P₀ : (Fin 256 → Bool) → ℤ) (w_sign θ : ℤ) :
    min secpNegationEvenClass.card secpNegationOddClass.card ≤
      ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
        decide (θ ≤ P₀ (fun i : Fin 256 => encodeCompressedSecp k i.castSucc) +
          (if encodeCompressedSecp k ⟨256, by decide⟩ then w_sign else 0)) ≠
        decide (k % 2 = 1)).card := by
  classical
  let f : ℕ → Bool := fun k =>
    decide (θ ≤ P₀ (compressedXBits k) + if compressedSignBit k then w_sign else 0)
  let Err : Finset ℕ := (Finset.Icc 1 (Secp256k1.n - 1)).filter fun k => f k ≠ decide (k % 2 = 1)
  change min secpNegationEvenClass.card secpNegationOddClass.card ≤ Err.card
  let half : ℕ := (Secp256k1.n - 1) / 2
  have hn_half : 2 * half = Secp256k1.n - 1 := by decide
  have hn_pos : 1 < Secp256k1.n := by decide
  let pick : ℕ → ℕ := fun k => if k ∈ Err then k else Secp256k1.n - k
  have hpick_inj : Set.InjOn pick (Finset.Icc 1 half : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    dsimp only [pick] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · omega
    · omega
    · omega
  by_cases hw : 0 ≤ w_sign
  · -- When `w_sign ≥ 0`, every pair `{k, n - k}` with `k ∈ secpNegationEvenClass` has an error!
    have hmaps : ∀ k ∈ secpNegationEvenClass, pick k ∈ Err := by
      intro k hk
      rw [secpNegationEvenClass, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkhalf⟩, hiff⟩ := hk
      have hkn : k < Secp256k1.n := by omega
      have hk_mem : k ∈ Finset.Icc 1 (Secp256k1.n - 1) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [pick]
      by_cases hkErr : k ∈ Err
      · simp [hkErr]
      · simp only [hkErr, ↓reduceIte]
        rw [Finset.mem_filter]
        refine ⟨hnk_mem, ?_⟩
        intro hnk_ok
        have hk_ok : f k = decide (k % 2 = 1) := by
          by_contra hne
          exact hkErr (Finset.mem_filter.mpr ⟨hk_mem, hne⟩)
        have hxneg := compressedXBits_neg hk1 hkn
        have hsneg := compressedSignBit_neg hk1 hkn
        have hlsbneg := secp256k1_lsb_negation_flip hk1 hkn
        rw [hlsbneg] at hnk_ok
        by_cases hkodd : k % 2 = 1
        · have hy0 : (ptY k).val % 2 = 0 := hiff.mp hkodd
          have hsb : compressedSignBit k = false := by
            unfold compressedSignBit encodeCompressedSecp
            simp only [lt_self_iff_false, ↓reduceIte]
            exact decide_eq_false (by omega)
          have h1 : θ ≤ P₀ (compressedXBits k) := by
            simp only [f, hsb, Bool.false_eq_true, ↓reduceIte, add_zero, hkodd,
              decide_true] at hk_ok
            exact of_decide_eq_true hk_ok
          have h2 : ¬ (θ ≤ P₀ (compressedXBits k) + w_sign) := by
            simp only [f, hxneg, hsneg, hsb, Bool.not_false, ↓reduceIte, hkodd,
              decide_true, Bool.not_true] at hnk_ok
            exact of_decide_eq_false hnk_ok
          omega
        · have hy1 : (ptY k).val % 2 = 1 := by
            have hyne0 : (ptY k).val % 2 ≠ 0 := fun h0 => hkodd (hiff.mpr h0)
            omega
          have hsb : compressedSignBit k = true := by
            unfold compressedSignBit encodeCompressedSecp
            simp only [lt_self_iff_false, ↓reduceIte]
            exact decide_eq_true hy1
          have h1 : ¬ (θ ≤ P₀ (compressedXBits k) + w_sign) := by
            simp only [f, hsb, ↓reduceIte, hkodd, decide_false] at hk_ok
            exact of_decide_eq_false hk_ok
          have h2 : θ ≤ P₀ (compressedXBits k) := by
            simp only [f, hxneg, hsneg, hsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              add_zero, hkodd, decide_false, Bool.not_false] at hnk_ok
            exact of_decide_eq_true hnk_ok
          omega
    have hcard : secpNegationEvenClass.card ≤ Err.card := by
      have hinj_sub : Set.InjOn pick (secpNegationEvenClass : Set ℕ) :=
        hpick_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      exact Finset.card_le_card_of_injOn pick (fun k hk => hmaps k hk) hinj_sub
    exact le_trans (min_le_left _ _) hcard
  · -- When `w_sign < 0`, every pair `{k, n - k}` with `k ∈ secpNegationOddClass` has an error!
    have hmaps : ∀ k ∈ secpNegationOddClass, pick k ∈ Err := by
      intro k hk
      rw [secpNegationOddClass, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkhalf⟩, hiff⟩ := hk
      have hkn : k < Secp256k1.n := by omega
      have hk_mem : k ∈ Finset.Icc 1 (Secp256k1.n - 1) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
      have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [pick]
      by_cases hkErr : k ∈ Err
      · simp [hkErr]
      · simp only [hkErr, ↓reduceIte]
        rw [Finset.mem_filter]
        refine ⟨hnk_mem, ?_⟩
        intro hnk_ok
        have hk_ok : f k = decide (k % 2 = 1) := by
          by_contra hne
          exact hkErr (Finset.mem_filter.mpr ⟨hk_mem, hne⟩)
        have hxneg := compressedXBits_neg hk1 hkn
        have hsneg := compressedSignBit_neg hk1 hkn
        have hlsbneg := secp256k1_lsb_negation_flip hk1 hkn
        rw [hlsbneg] at hnk_ok
        by_cases hkodd : k % 2 = 1
        · have hy1 : (ptY k).val % 2 = 1 := hiff.mp hkodd
          have hsb : compressedSignBit k = true := by
            unfold compressedSignBit encodeCompressedSecp
            simp only [lt_self_iff_false, ↓reduceIte]
            exact decide_eq_true hy1
          have h1 : θ ≤ P₀ (compressedXBits k) + w_sign := by
            simp only [f, hsb, ↓reduceIte, hkodd, decide_true] at hk_ok
            exact of_decide_eq_true hk_ok
          have h2 : ¬ (θ ≤ P₀ (compressedXBits k)) := by
            simp only [f, hxneg, hsneg, hsb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              add_zero, hkodd, decide_true, Bool.not_true] at hnk_ok
            exact of_decide_eq_false hnk_ok
          omega
        · have hy0 : (ptY k).val % 2 = 0 := by
            have hyne1 : (ptY k).val % 2 ≠ 1 := fun h1 => hkodd (hiff.mpr h1)
            omega
          have hsb : compressedSignBit k = false := by
            unfold compressedSignBit encodeCompressedSecp
            simp only [lt_self_iff_false, ↓reduceIte]
            exact decide_eq_false (by omega)
          have h1 : ¬ (θ ≤ P₀ (compressedXBits k)) := by
            simp only [f, hsb, Bool.false_eq_true, ↓reduceIte, add_zero, hkodd,
              decide_false] at hk_ok
            exact of_decide_eq_false hk_ok
          have h2 : θ ≤ P₀ (compressedXBits k) + w_sign := by
            simp only [f, hxneg, hsneg, hsb, Bool.not_false, ↓reduceIte, hkodd,
              decide_false, Bool.not_false] at hnk_ok
            exact of_decide_eq_true hnk_ok
          omega
    have hcard : secpNegationOddClass.card ≤ Err.card := by
      have hinj_sub : Set.InjOn pick (secpNegationOddClass : Set ℕ) :=
        hpick_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
      exact Finset.card_le_card_of_injOn pick (fun k hk => hmaps k hk) hinj_sub
    exact le_trans (min_le_right _ _) hcard

/-- Direct approximate error lower bound for EVERY depth-1 `TC⁰` circuit `C : TC0Circuit 257 1`. -/
theorem secp256k1_lsb_TC0_depth1_error_lower_bound (C : TC0Circuit 257 1) :
    min secpNegationEvenClass.card secpNegationOddClass.card ≤
      ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
        C.eval (encodeCompressedSecp k) ≠ decide (k % 2 = 1)).card := by
  obtain ⟨w, θ, hLTF⟩ := tc0_depth1_eq_LTF C
  have hcongr :
      ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
        C.eval (encodeCompressedSecp k) ≠ decide (k % 2 = 1)) =
      ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
        decide (θ ≤ (∑ i : Fin 256, if encodeCompressedSecp k i.castSucc then w i.castSucc else 0) +
          (if encodeCompressedSecp k ⟨256, by decide⟩ then w ⟨256, by decide⟩ else 0)) ≠
        decide (k % 2 = 1)) := by
    ext k
    simp only [Finset.mem_filter, hLTF, evalLTF]
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hcongr]
  exact secp256k1_lsb_additive_ptf_error_lower_bound
    (fun xb => ∑ i : Fin 256, if xb i then w i.castSucc else 0) (w ⟨256, by decide⟩) θ

/-! ## 3. Purely Algebraic GLV Endomorphism & Exact 255-of-256 Bit Dichotomy (Uncompressed + Compressed) -/

private theorem beta_cube_eq_one : ((Secp256k1.beta : ZMod Secp256k1.p)) ^ 3 = 1 := by
  have hmod : (Secp256k1.beta ^ 3) % Secp256k1.p = 1 % Secp256k1.p := by decide
  have hcast : ((Secp256k1.beta ^ 3 : ℕ) : ZMod Secp256k1.p) = ((1 : ℕ) : ZMod Secp256k1.p) := by
    rw [← ZMod.natCast_mod (Secp256k1.beta ^ 3) Secp256k1.p,
      ← ZMod.natCast_mod 1 Secp256k1.p, hmod]
  simpa using hcast

private theorem beta_ne_zero : (Secp256k1.beta : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have h1 : ((Secp256k1.beta : ZMod Secp256k1.p)) ^ 3 = 0 := by rw [h0, zero_pow (by decide)]
  rw [beta_cube_eq_one] at h1
  exact one_ne_zero h1

private theorem secp_aff_a₁ : Secp256k1.affCurve.a₁ = 0 := rfl
private theorem secp_aff_a₂ : Secp256k1.affCurve.a₂ = 0 := rfl
private theorem secp_aff_a₃ : Secp256k1.affCurve.a₃ = 0 := rfl
private theorem secp_aff_a₄ : Secp256k1.affCurve.a₄ = 0 := rfl
private theorem secp_aff_a₆ : Secp256k1.affCurve.a₆ = 7 := rfl

private theorem secp_aff_negY (x y : ZMod Secp256k1.p) : Secp256k1.affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, secp_aff_a₁, secp_aff_a₃]; ring

private theorem secp_aff_addX (x₁ x₂ ℓ : ZMod Secp256k1.p) :
    Secp256k1.affCurve.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, secp_aff_a₁, secp_aff_a₂]; ring

private theorem secp_aff_addY (x₁ x₂ y₁ ℓ : ZMod Secp256k1.p) :
    Secp256k1.affCurve.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, secp_aff_negY, secp_aff_addX]

theorem glv_nonsingular {x y : ZMod Secp256k1.p}
    (hns : Secp256k1.affCurve.Nonsingular x y) :
    Secp256k1.affCurve.Nonsingular ((Secp256k1.beta : ZMod Secp256k1.p) * x) y := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero Secp256k1.curve_Δ_ne_zero]
  have heq : Secp256k1.affCurve.Equation x y := hns.1
  rw [WeierstrassCurve.Affine.equation_iff, secp_aff_a₁, secp_aff_a₂, secp_aff_a₃, secp_aff_a₄,
    secp_aff_a₆] at heq ⊢
  simp only [zero_mul, add_zero] at heq ⊢
  rw [mul_pow, beta_cube_eq_one, one_mul]
  exact heq

/-- The Gallant–Lambert–Vanstone (GLV) endomorphism `φ : E(𝔽_p) → E(𝔽_p)`, `(x, y) ↦ (β·x, y)`. -/
def glvEndoFn : Secp256k1.affCurve.Point → Secp256k1.affCurve.Point
  | 0 => 0
  | .some x y hns => .some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y (glv_nonsingular hns)

theorem glvEndoFn_add (P Q : Secp256k1.affCurve.Point) :
    glvEndoFn (P + Q) = glvEndoFn P + glvEndoFn Q := by
  set β : ZMod Secp256k1.p := (Secp256k1.beta : ZMod Secp256k1.p)
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one
  have hβne : β ≠ 0 := beta_ne_zero
  cases P with
  | zero =>
      change glvEndoFn (0 + Q) = 0 + glvEndoFn Q
      rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
          change glvEndoFn (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) =
            glvEndoFn (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) + 0
          rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
          by_cases hneg : x₁ = x₂ ∧ y₁ = Secp256k1.affCurve.negY x₂ y₂
          · rcases hneg with ⟨hx, hy⟩
            have hL := WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy (h₁ := h₁) (h₂ := h₂)
            have hR := WeierstrassCurve.Affine.Point.add_of_Y_eq
              (congrArg (β * ·) hx)
              (by rw [secp_aff_negY] at hy ⊢; exact hy)
              (h₁ := glv_nonsingular h₁) (h₂ := glv_nonsingular h₂)
            simp only [glvEndoFn, hL, hR]
          · have hneg' : ¬ (β * x₁ = β * x₂ ∧ y₁ = Secp256k1.affCurve.negY (β * x₂) y₂) := by
              rintro ⟨hbx, hby⟩
              apply hneg
              refine ⟨mul_left_cancel₀ hβne hbx, ?_⟩
              rw [secp_aff_negY] at hby ⊢
              exact hby
            have hL := WeierstrassCurve.Affine.Point.add_some hneg (h₁ := h₁) (h₂ := h₂)
            have hR := WeierstrassCurve.Affine.Point.add_some hneg'
              (h₁ := glv_nonsingular h₁) (h₂ := glv_nonsingular h₂)
            change glvEndoFn (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
                WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) =
              WeierstrassCurve.Affine.Point.some (β * x₁) y₁ (glv_nonsingular h₁) +
                WeierstrassCurve.Affine.Point.some (β * x₂) y₂ (glv_nonsingular h₂)
            rw [hL, hR]
            simp only [glvEndoFn, WeierstrassCurve.Affine.Point.some.injEq]
            have hsl : Secp256k1.affCurve.slope (β * x₁) (β * x₂) y₁ y₂ =
                β ^ 2 * Secp256k1.affCurve.slope x₁ x₂ y₁ y₂ := by
              by_cases hx : x₁ = x₂
              · subst hx
                have hyne : y₁ ≠ Secp256k1.affCurve.negY x₁ y₂ := fun hy => hneg ⟨rfl, hy⟩
                have hyeq : y₁ = y₂ := by
                  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with heq | hne'
                  · exact heq
                  · exact absurd hne' hyne
                subst hyeq
                have hyne' : y₁ ≠ Secp256k1.affCurve.negY (β * x₁) y₁ := by
                  rw [secp_aff_negY] at hyne ⊢; exact hyne
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne',
                  WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne,
                  secp_aff_negY, secp_aff_negY, secp_aff_a₁, secp_aff_a₂, secp_aff_a₄]
                ring
              · have hbxne : β * x₁ ≠ β * x₂ := fun h => hx (mul_left_cancel₀ hβne h)
                rw [WeierstrassCurve.Affine.slope_of_X_ne hbxne,
                  WeierstrassCurve.Affine.slope_of_X_ne hx]
                have hdenom : β * x₁ - β * x₂ = β * (x₁ - x₂) := by ring
                have hβinv : β⁻¹ = β ^ 2 := by
                  apply mul_left_cancel₀ hβne
                  rw [mul_inv_cancel₀ hβne, ← pow_succ', hβ3]
                rw [hdenom, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, hβinv]
                ring
            set ℓ := Secp256k1.affCurve.slope x₁ x₂ y₁ y₂
            rw [hsl]
            constructor
            · rw [secp_aff_addX, secp_aff_addX]
              calc β * (ℓ ^ 2 - x₁ - x₂)
                  = β * 1 * ℓ ^ 2 - β * x₁ - β * x₂ := by ring
                _ = β * β ^ 3 * ℓ ^ 2 - β * x₁ - β * x₂ := by rw [hβ3]
                _ = (β ^ 2 * ℓ) ^ 2 - β * x₁ - β * x₂ := by ring
            · rw [secp_aff_addY, secp_aff_addY]
              calc -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁)
                  = -(1 * 1 * ℓ ^ 3 - 1 * ℓ * (2 * x₁ + x₂) + y₁) := by ring
                _ = -(β ^ 3 * β ^ 3 * ℓ ^ 3 - β ^ 3 * ℓ * (2 * x₁ + x₂) + y₁) := by rw [hβ3]
                _ = -(β ^ 2 * ℓ * ((β ^ 2 * ℓ) ^ 2 - β * x₁ - β * x₂ - β * x₁) + y₁) := by ring

/-- The GLV endomorphism as a verified `AddMonoidHom` on `Secp256k1.affCurve.Point`. -/
def glvEndo : Secp256k1.affCurve.Point →+ Secp256k1.affCurve.Point where
  toFun := glvEndoFn
  map_zero' := rfl
  map_add' := glvEndoFn_add

/-- **Universal GLV Coordinate Identity (`pt_glv`):**
For EVERY scalar `k ∈ 1..n-1` on Bitcoin's `secp256k1`, `(lam * k % n) • G = (β · ptX k, ptY k)`.
In particular, `ptY ((lam * k) % n) = ptY k` holds identically with ZERO scalar-multiplication
computation! -/
theorem pt_glv {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    1 ≤ (Secp256k1.lam * k) % Secp256k1.n ∧
    (Secp256k1.lam * k) % Secp256k1.n < Secp256k1.n ∧
    ptX ((Secp256k1.lam * k) % Secp256k1.n) = (Secp256k1.beta : ZMod Secp256k1.p) * ptX k ∧
    ptY ((Secp256k1.lam * k) % Secp256k1.n) = ptY k := by
  have hlt : (Secp256k1.lam * k) % Secp256k1.n < Secp256k1.n :=
    Nat.mod_lt _ Secp256k1.n_prime.pos
  have hne0 : (Secp256k1.lam * k) % Secp256k1.n ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.n ∣ Secp256k1.lam * k := Nat.dvd_of_mod_eq_zero h0
    rcases Secp256k1.n_prime.dvd_mul.mp hdvd with hlam | hk
    · have hle : Secp256k1.n ≤ Secp256k1.lam := Nat.le_of_dvd (by decide) hlam
      have hgt : Secp256k1.lam < Secp256k1.n := by decide
      omega
    · have hle : Secp256k1.n ≤ k := Nat.le_of_dvd (by omega) hk
      omega
  have hpos : 1 ≤ (Secp256k1.lam * k) % Secp256k1.n := by omega
  refine ⟨hpos, hlt, ?_⟩
  have hglv_G : glvEndo Secp256k1.G = Secp256k1.lam • Secp256k1.G := by
    rw [Secp256k1.glv_on_G]
    change WeierstrassCurve.Affine.Point.some ((Secp256k1.beta : ZMod Secp256k1.p) *
      (Secp256k1.Gx : ZMod Secp256k1.p)) (Secp256k1.Gy : ZMod Secp256k1.p) _ =
      WeierstrassCurve.Affine.Point.some ((Secp256k1.beta * Secp256k1.Gx : ℕ) : ZMod Secp256k1.p)
      (Secp256k1.Gy : ZMod Secp256k1.p) _
    simp only [Nat.cast_mul]
  have hsmul : glvEndo (k • Secp256k1.G) = ((Secp256k1.lam * k) % Secp256k1.n) • Secp256k1.G := by
    rw [map_nsmul, hglv_G, smul_smul, mul_comm k Secp256k1.lam]
    conv_lhs =>
      rw [← Nat.div_add_mod (Secp256k1.lam * k) Secp256k1.n,
        mul_comm Secp256k1.n ((Secp256k1.lam * k) / Secp256k1.n)]
    rw [add_nsmul, mul_nsmul', Secp256k1.n_nsmul_G, nsmul_zero, zero_add]
  obtain ⟨hns, hP, _, _⟩ := pt_spec hk1 hkn
  obtain ⟨hns', hP', _, _⟩ := pt_spec hpos hlt
  rw [hP, hP'] at hsmul
  change WeierstrassCurve.Affine.Point.some
      ((Secp256k1.beta : ZMod Secp256k1.p) * ptX k) (ptY k) _ =
    WeierstrassCurve.Affine.Point.some
      (ptX ((Secp256k1.lam * k) % Secp256k1.n)) (ptY ((Secp256k1.lam * k) % Secp256k1.n)) hns'
    at hsmul
  have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsmul
  exact ⟨hinj.1.symm, hinj.2.symm⟩

/-- The 256 `x`-coordinate bits (indices `1..256`) of an uncompressed 513-bit `secp256k1` point. -/
def uncompressedXBits (P : Secp256k1.Subgroup) : Fin 256 → Bool :=
  fun i => encodeSecpPoint P ⟨i.val + 1, by omega⟩

/-- The 256 `y`-coordinate bits (indices `257..512`) of an uncompressed 513-bit `secp256k1` point. -/
def uncompressedYBits (P : Secp256k1.Subgroup) : Fin 256 → Bool :=
  fun i => encodeSecpPoint P ⟨i.val + 257, by omega⟩

private theorem encodeSecpPoint_nsmul_bits {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    encodeSecpPoint (k • Secp256k1.gen) ⟨0, by decide⟩ = true ∧
    uncompressedXBits (k • Secp256k1.gen) = (fun i : Fin 256 => (ptX k).val.testBit i.val) ∧
    uncompressedYBits (k • Secp256k1.gen) = (fun i : Fin 256 => (ptY k).val.testBit i.val) := by
  obtain ⟨hns, hP, _, _⟩ := pt_spec hk1 hkn
  have hval : (k • Secp256k1.gen).1 = WeierstrassCurve.Affine.Point.some (ptX k) (ptY k) hns := by
    have h1 : (k • Secp256k1.gen).1 = k • Secp256k1.G := rfl
    rw [h1, hP]
  refine ⟨?_, ?_, ?_⟩
  · unfold encodeSecpPoint encodeAffinePoint
    rw [hval]; simp
  · funext i
    unfold uncompressedXBits encodeSecpPoint encodeAffinePoint
    rw [hval]
    have h2 : i.val + 1 ≤ 256 := by omega
    simp [h2]
  · funext i
    unfold uncompressedYBits encodeSecpPoint encodeAffinePoint
    rw [hval]
    have h2 : ¬ (i.val + 257 ≤ 256) := by omega
    simp [h2]

/-- General GLV-negation rectangle obstruction: for ANY target Boolean predicate `tgt : ℕ → Bool`
and ANY scalar `k ∈ 1..n-1` whose GLV-negation rectangle `(k, n - k, lk, n - lk)` (where
`lk = (lam * k) % n`) takes alternating values `(true, false, false, true)` or
`(false, true, true, false)`, NO uncompressed 513-bit separable-`(x, y)` threshold function
`decide (θ ≤ P_x(x_bits) + P_y(y_bits))` AND NO compressed 257-bit additive-sign threshold
function `decide (θ ≤ P₀(x_bits) + w_sign * y_parity)` can compute `tgt` on `Icc 1 (n - 1)`! -/
theorem glv_rectangle_obstruction (tgt : ℕ → Bool) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n)
    (hflip1 : tgt k ≠ tgt (Secp256k1.n - k))
    (hflip2 : tgt ((Secp256k1.lam * k) % Secp256k1.n) ≠
      tgt (Secp256k1.n - (Secp256k1.lam * k) % Secp256k1.n))
    (hflip3 : tgt k ≠ tgt ((Secp256k1.lam * k) % Secp256k1.n)) :
    (∀ (P_x P_y : (Fin 256 → Bool) → ℤ) (θ : ℤ),
      ¬ ∀ m ∈ Finset.Icc 1 (Secp256k1.n - 1),
        decide (θ ≤ P_x (uncompressedXBits (m • Secp256k1.gen)) +
          P_y (uncompressedYBits (m • Secp256k1.gen))) = tgt m) ∧
    (∀ (P₀ : (Fin 256 → Bool) → ℤ) (w_sign θ : ℤ),
      ¬ ∀ m ∈ Finset.Icc 1 (Secp256k1.n - 1),
        decide (θ ≤ P₀ (compressedXBits m) + (if compressedSignBit m then w_sign else 0)) =
        tgt m) := by
  obtain ⟨hlk1, hlkn, _, hYglv⟩ := pt_glv hk1 hkn
  set lk := (Secp256k1.lam * k) % Secp256k1.n
  have hk_mem : k ∈ Finset.Icc 1 (Secp256k1.n - 1) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
  have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlk_mem : lk ∈ Finset.Icc 1 (Secp256k1.n - 1) := Finset.mem_Icc.mpr ⟨hlk1, by omega⟩
  have hnlk_mem : Secp256k1.n - lk ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hXk := encodeSecpPoint_nsmul_bits hk1 hkn
  have hXnk := encodeSecpPoint_nsmul_bits (k := Secp256k1.n - k) (by omega) (by omega)
  have hXlk := encodeSecpPoint_nsmul_bits hlk1 hlkn
  have hXnlk := encodeSecpPoint_nsmul_bits (k := Secp256k1.n - lk) (by omega) (by omega)
  have hneg_k := pt_neg hk1 hkn
  have hneg_lk := pt_neg hlk1 hlkn
  have hX_k_eq : uncompressedXBits (k • Secp256k1.gen) =
      uncompressedXBits ((Secp256k1.n - k) • Secp256k1.gen) := by
    rw [hXk.2.1, hXnk.2.1, hneg_k.1]
  have hX_lk_eq : uncompressedXBits (lk • Secp256k1.gen) =
      uncompressedXBits ((Secp256k1.n - lk) • Secp256k1.gen) := by
    rw [hXlk.2.1, hXnlk.2.1, hneg_lk.1]
  have hY_pos_eq : uncompressedYBits (k • Secp256k1.gen) =
      uncompressedYBits (lk • Secp256k1.gen) := by
    rw [hXk.2.2, hXlk.2.2, hYglv]
  have hY_neg_eq : uncompressedYBits ((Secp256k1.n - k) • Secp256k1.gen) =
      uncompressedYBits ((Secp256k1.n - lk) • Secp256k1.gen) := by
    rw [hXnk.2.2, hXnlk.2.2, hneg_k.2, hneg_lk.2, hYglv]
  have hcS_pos_eq : compressedSignBit k = compressedSignBit lk := by
    unfold compressedSignBit encodeCompressedSecp
    simp only [lt_self_iff_false, ↓reduceIte, hYglv]
  have hcS_neg_eq : compressedSignBit (Secp256k1.n - k) = compressedSignBit (Secp256k1.n - lk) := by
    rw [compressedSignBit_neg hk1 hkn, compressedSignBit_neg hlk1 hlkn, hcS_pos_eq]
  -- Determine the 4 target labels: either `(T, F, F, T)` or `(F, T, T, F)`.
  have hpat :
      (tgt k = true ∧ tgt (Secp256k1.n - k) = false ∧
        tgt lk = false ∧ tgt (Secp256k1.n - lk) = true) ∨
      (tgt lk = true ∧ tgt (Secp256k1.n - lk) = false ∧
        tgt k = false ∧ tgt (Secp256k1.n - k) = true) := by
    cases hk_t : tgt k <;> cases hnk_t : tgt (Secp256k1.n - k) <;>
      cases hlk_t : tgt lk <;> cases hnlk_t : tgt (Secp256k1.n - lk) <;>
      simp_all
  constructor
  · intro P_x P_y θ hcomp
    let f₀ : ℕ → ℤ := fun m => P_x (uncompressedXBits (m • Secp256k1.gen))
    let f₁ : ℕ → ℤ := fun m => P_y (uncompressedYBits (m • Secp256k1.gen))
    rcases hpat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine additive_switch_obstruction f₀ f₁ θ k (Secp256k1.n - k) lk (Secp256k1.n - lk)
        ⟨by dsimp [f₀]; rw [hX_k_eq], by dsimp [f₀]; rw [hX_lk_eq]⟩
        ⟨by dsimp [f₁]; rw [hY_pos_eq], by dsimp [f₁]; rw [hY_neg_eq]⟩
        ⟨?_, ?_, ?_, ?_⟩
      · simpa [f₀, f₁, h1] using hcomp k hk_mem
      · simpa [f₀, f₁, h2] using hcomp (Secp256k1.n - k) hnk_mem
      · simpa [f₀, f₁, h3] using hcomp lk hlk_mem
      · simpa [f₀, f₁, h4] using hcomp (Secp256k1.n - lk) hnlk_mem
    · refine additive_switch_obstruction f₀ f₁ θ lk (Secp256k1.n - lk) k (Secp256k1.n - k)
        ⟨by dsimp [f₀]; rw [hX_lk_eq], by dsimp [f₀]; rw [hX_k_eq]⟩
        ⟨by dsimp [f₁]; rw [hY_pos_eq], by dsimp [f₁]; rw [hY_neg_eq]⟩
        ⟨?_, ?_, ?_, ?_⟩
      · simpa [f₀, f₁, h1] using hcomp lk hlk_mem
      · simpa [f₀, f₁, h2] using hcomp (Secp256k1.n - lk) hnlk_mem
      · simpa [f₀, f₁, h3] using hcomp k hk_mem
      · simpa [f₀, f₁, h4] using hcomp (Secp256k1.n - k) hnk_mem
  · intro P₀ w_sign θ hcomp
    let f₀ : ℕ → ℤ := fun m => P₀ (compressedXBits m)
    let f₁ : ℕ → ℤ := fun m => if compressedSignBit m then w_sign else 0
    rcases hpat with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · refine additive_switch_obstruction f₀ f₁ θ k (Secp256k1.n - k) lk (Secp256k1.n - lk)
        ⟨by dsimp [f₀]; rw [compressedXBits_neg hk1 hkn],
          by dsimp [f₀]; rw [compressedXBits_neg hlk1 hlkn]⟩
        ⟨by dsimp [f₁]; rw [hcS_pos_eq], by dsimp [f₁]; rw [hcS_neg_eq]⟩
        ⟨?_, ?_, ?_, ?_⟩
      · simpa [f₀, f₁, h1] using hcomp k hk_mem
      · simpa [f₀, f₁, h2] using hcomp (Secp256k1.n - k) hnk_mem
      · simpa [f₀, f₁, h3] using hcomp lk hlk_mem
      · simpa [f₀, f₁, h4] using hcomp (Secp256k1.n - lk) hnlk_mem
    · refine additive_switch_obstruction f₀ f₁ θ lk (Secp256k1.n - lk) k (Secp256k1.n - k)
        ⟨by dsimp [f₀]; rw [compressedXBits_neg hlk1 hlkn],
          by dsimp [f₀]; rw [compressedXBits_neg hk1 hkn]⟩
        ⟨by dsimp [f₁]; rw [hcS_pos_eq], by dsimp [f₁]; rw [hcS_neg_eq]⟩
        ⟨?_, ?_, ?_, ?_⟩
      · simpa [f₀, f₁, h1] using hcomp lk hlk_mem
      · simpa [f₀, f₁, h2] using hcomp (Secp256k1.n - lk) hnlk_mem
      · simpa [f₀, f₁, h3] using hcomp k hk_mem
      · simpa [f₀, f₁, h4] using hcomp (Secp256k1.n - k) hnk_mem

private theorem sum_fin513_split (f : Fin 513 → ℤ) :
    (∑ i : Fin 513, f i) =
      f ⟨0, by decide⟩ +
        (∑ i : Fin 256, f ⟨i.val + 1, by omega⟩) +
        (∑ i : Fin 256, f ⟨i.val + 257, by omega⟩) := by
  have h1 : (∑ i : Fin 513, f i) = f 0 + ∑ j : Fin 512, f j.succ := Fin.sum_univ_succ f
  rw [h1]
  have h2 : (∑ j : Fin 512, f j.succ) =
      (∑ i : Fin 256, f ⟨i.val + 1, by omega⟩) +
        (∑ i : Fin 256, f ⟨i.val + 257, by omega⟩) := by
    have hsplit := Fin.sum_univ_add (a := 256) (b := 256) (fun j : Fin (256 + 256) =>
      f ⟨j.val + 1, by omega⟩)
    have hcast : (∑ j : Fin 512, f j.succ) =
        ∑ j : Fin (256 + 256), f ⟨j.val + 1, by omega⟩ := rfl
    rw [hcast, hsplit]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    congr 1; ext; simp [Fin.natAdd]; omega
  rw [h2, add_assoc]
  rfl

private theorem evalLTF_513_eq_separable (w : Fin 513 → ℤ) (θ : ℤ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < Secp256k1.n) :
    evalLTF w θ (encodeSecpPoint (m • Secp256k1.gen)) =
      decide (θ ≤
        (w ⟨0, by decide⟩ + ∑ i : Fin 256, if uncompressedXBits (m • Secp256k1.gen) i then
            w ⟨i.val + 1, by omega⟩ else 0) +
        (∑ i : Fin 256, if uncompressedYBits (m • Secp256k1.gen) i then
            w ⟨i.val + 257, by omega⟩ else 0)) := by
  unfold evalLTF
  rw [sum_fin513_split]
  have h0 := (encodeSecpPoint_nsmul_bits hm1 hmn).1
  simp only [h0, ↓reduceIte, uncompressedXBits, uncompressedYBits]
  rfl

/-- **Unconditional Uncompressed 513-Bit `secp256k1` `x`-`y` Interaction Requirement:**
NO separable-coordinate threshold function `decide (θ ≤ P_x(x_bits) + P_y(y_bits))` (with
COMPLETELY UNRESTRICTED `P_x, P_y : (Fin 256 → Bool) → ℤ` of degree up to `256`!) computes
`secp256k1` private-key `lsb(k)` on uncompressed 513-bit points `encodeSecpPoint (k • gen)`. -/
theorem secp256k1_uncompressed_lsb_requires_xy_interaction
    (P_x P_y : (Fin 256 → Bool) → ℤ) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P_x (uncompressedXBits (k • Secp256k1.gen)) +
        P_y (uncompressedYBits (k • Secp256k1.gen))) = decide (k % 2 = 1) := by
  have h := (glv_rectangle_obstruction (fun m => decide (m % 2 = 1)) (k := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  exact h P_x P_y θ

/-- **Unconditional Uncompressed 513-Bit `secp256k1` `LTF` Impossibility:**
NO arbitrary unbounded-weight 513-bit linear threshold function computes `secp256k1` `lsb(k)`. -/
theorem secp256k1_uncompressed_lsb_not_in_LTF (w : Fin 513 → ℤ) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalLTF w θ (encodeSecpPoint (k • Secp256k1.gen)) = decide (k % 2 = 1) := by
  intro hcomp
  refine secp256k1_uncompressed_lsb_requires_xy_interaction
    (fun xb => w ⟨0, by decide⟩ + ∑ i : Fin 256, if xb i then w ⟨i.val + 1, by omega⟩ else 0)
    (fun yb => ∑ i : Fin 256, if yb i then w ⟨i.val + 257, by omega⟩ else 0) θ ?_
  intro k hk
  have hki := Finset.mem_Icc.mp hk
  have hn1 : 1 < Secp256k1.n := by decide
  rw [← evalLTF_513_eq_separable w θ hki.1 (by omega), hcomp k hk]

/-- **Unconditional Uncompressed 513-Bit `secp256k1` Depth-1 `TC⁰` Impossibility:**
NO depth-1 `TC⁰` circuit `C : TC0Circuit 513 1` (arbitrary unbounded integer weights!) computes
`secp256k1` private-key `lsb(k)` on uncompressed 513-bit points. -/
theorem secp256k1_uncompressed_lsb_not_in_TC0_depth1 (C : TC0Circuit 513 1) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      C.eval (encodeSecpPoint (k • Secp256k1.gen)) = decide (k % 2 = 1) := by
  intro hcomp
  obtain ⟨w, θ, hLTF⟩ := tc0_depth1_eq_LTF C
  refine secp256k1_uncompressed_lsb_not_in_LTF w θ fun k hk => ?_
  rw [← hLTF (encodeSecpPoint (k • Secp256k1.gen)), hcomp k hk]

/-! ### Exact 255-of-256 Private-Key Bit Dichotomy (All `j ≠ 1` Obstructed; `j = 1` Sharp!) -/

/-- 18 pure scalars whose GLV-negation rectangles `{k, n - k, (lam*k)%n, n - (lam*k)%n}` exhibit
XOR switches on EVERY private-key bit `j : Fin 256` with `j.val ≠ 1` (zero `jacSMul` needed!). -/
private def glvBitWitnesses : List ℕ :=
  [ 0xBC572073E9AEC8603254FBDDCE8E1C5DBD30AEC0B46117300A854738FFFFFFF,
    0x3B1D12CF3B70509298AB182C3B1D01819CC3C1F59129BC759B0BFFFFFFFFFFFF,
    0xC7FFFFFFFFFFF,
    0x165EFFD1C76476513CA872F2CD2C4A3FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF,
    0x57,
    0x43FFFFFF,
    0xB70BC594AE4FD45FF48FAB0641A9EDD3FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF,
    0x2FFFFFFFFFFF,
    0x287F3C1A5B27D7,
    0x87FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF,
    0x25FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF,
    0x2B,
    0x781,
    0x3642798750226111,
    0x5,
    0xA7FF,
    0xC655A5977CCC63DE82AC7E1DAC565DA653391DF45AE86D1848DC1FFFFFFFFFFF,
    0x117E894E91FAF1C78141BB373DE814AC9CEAB67BBA82854AFFFFFFFFFFFFFFFF ]

private def glvSwitchMask (k : ℕ) : ℕ :=
  let lk := (Secp256k1.lam * k) % Secp256k1.n
  (k ^^^ (Secp256k1.n - k)) &&& (lk ^^^ (Secp256k1.n - lk)) &&& (k ^^^ lk)

private theorem glvBitWitnesses_in_range :
    glvBitWitnesses.all (fun k => decide (1 ≤ k) && decide (k < Secp256k1.n)) = true := by decide

private theorem glvBitWitnesses_cover_255_bits :
    (glvBitWitnesses.foldl (fun acc k => acc ||| glvSwitchMask k) 0) &&& (2 ^ 256 - 1) =
      2 ^ 256 - 3 := by decide

private theorem exists_glv_bit_witness (j : Fin 256) (hj : j.val ≠ 1) :
    ∃ k ∈ glvBitWitnesses,
      1 ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j.val ≠ (Secp256k1.n - k).testBit j.val ∧
      ((Secp256k1.lam * k) % Secp256k1.n).testBit j.val ≠
        (Secp256k1.n - (Secp256k1.lam * k) % Secp256k1.n).testBit j.val ∧
      k.testBit j.val ≠ ((Secp256k1.lam * k) % Secp256k1.n).testBit j.val := by
  have hfold_false : ∀ (L : List ℕ) (init : ℕ),
      init.testBit j.val = false →
      (∀ k ∈ L, (glvSwitchMask k).testBit j.val = false) →
      (L.foldl (fun acc k => acc ||| glvSwitchMask k) init).testBit j.val = false := by
    intro L
    induction L with
    | nil => intro init hi _; exact hi
    | cons a rest ih =>
        intro init hi hall
        simp only [List.foldl_cons]
        apply ih
        · rw [Nat.testBit_or, hi, hall a List.mem_cons_self]; rfl
        · intro k hk; exact hall k (List.mem_cons_of_mem _ hk)
  have hex : ∃ k ∈ glvBitWitnesses, (glvSwitchMask k).testBit j.val = true := by
    by_contra hnone
    push Not at hnone
    have hall_f : ∀ k ∈ glvBitWitnesses, (glvSwitchMask k).testBit j.val = false := fun k hk =>
      Bool.eq_false_iff.mpr (hnone k hk)
    have hf := hfold_false glvBitWitnesses 0 (Nat.zero_testBit j.val) hall_f
    have htb := congrArg (fun m => m.testBit j.val) glvBitWitnesses_cover_255_bits
    rw [Nat.testBit_and, hf, Bool.false_and] at htb
    have htarget : (2 ^ 256 - 3).testBit j.val = true := by
      have hsub : 2 ^ 256 - 3 = (2 ^ 256 - 1) ^^^ 2 := by decide
      rw [hsub, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt]
      have h2 : (2 : ℕ).testBit j.val = false := by
        have h2p : (2 : ℕ) = 2 ^ 1 := by decide
        rw [h2p, Nat.testBit_two_pow]
        exact decide_eq_false (Ne.symm hj)
      rw [h2]; rfl
    rw [htarget] at htb
    exact Bool.noConfusion htb
  rcases hex with ⟨k, hk_mem, hmask⟩
  have hrange := List.all_eq_true.mp glvBitWitnesses_in_range k hk_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
  refine ⟨k, hk_mem, hrange.1, hrange.2, ?_⟩
  unfold glvSwitchMask at hmask
  simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, bne_iff_ne] at hmask
  exact ⟨hmask.1.1, hmask.1.2, hmask.2⟩

/-- **255-of-256 Output Bits Require `x`-`y` Interaction on Uncompressed 513-Bit `secp256k1`:**
For EVERY private-key bit `j : Fin 256` with `j.val ≠ 1`, NO separable-coordinate threshold
function `decide (θ ≤ P_x(x_bits) + P_y(y_bits))` (arbitrary degree up to `256` in `x` and `y`)
computes `k.testBit j.val` on `Icc 1 (n - 1)`. -/
theorem secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction
    (j : Fin 256) (hj : j.val ≠ 1) (P_x P_y : (Fin 256 → Bool) → ℤ) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P_x (uncompressedXBits (k • Secp256k1.gen)) +
        P_y (uncompressedYBits (k • Secp256k1.gen))) = k.testBit j.val := by
  obtain ⟨k, _, hk1, hkn, hf1, hf2, hf3⟩ := exists_glv_bit_witness j hj
  exact (glv_rectangle_obstruction (fun m => m.testBit j.val) hk1 hkn hf1 hf2 hf3).1 P_x P_y θ

/-- **255-of-256 Output Bits Cannot Be Computed by ANY Depth-1 `TC⁰` Circuit on Uncompressed
513-Bit `secp256k1` (`TC0Circuit 513 1`):** -/
theorem secp256k1_all_bits_ne_one_uncompressed_not_in_TC0_depth1
    (j : Fin 256) (hj : j.val ≠ 1) (C : TC0Circuit 513 1) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      C.eval (encodeSecpPoint (k • Secp256k1.gen)) = k.testBit j.val := by
  intro hcomp
  obtain ⟨w, θ, hLTF⟩ := tc0_depth1_eq_LTF C
  refine secp256k1_all_bits_ne_one_uncompressed_requires_xy_interaction j hj
    (fun xb => w ⟨0, by decide⟩ + ∑ i : Fin 256, if xb i then w ⟨i.val + 1, by omega⟩ else 0)
    (fun yb => ∑ i : Fin 256, if yb i then w ⟨i.val + 257, by omega⟩ else 0) θ ?_
  intro k hk
  have hki := Finset.mem_Icc.mp hk
  have hn1 : 1 < Secp256k1.n := by decide
  rw [← evalLTF_513_eq_separable w θ hki.1 (by omega), ← hLTF, hcomp k hk]

/-- **255-of-256 Output Bits Require `x`-`y_parity` Interaction on Compressed 257-Bit `secp256k1`:**
For EVERY private-key bit `j : Fin 256` with `j.val ≠ 1`, NO additive-sign PTF
`decide (θ ≤ P₀(x_bits) + w_sign * y_parity)` (arbitrary degree up to `256` in `x`) computes
`k.testBit j.val` on `Icc 1 (n - 1)`. -/
theorem secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction
    (j : Fin 256) (hj : j.val ≠ 1) (P₀ : (Fin 256 → Bool) → ℤ) (w_sign θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P₀ (compressedXBits k) + (if compressedSignBit k then w_sign else 0)) =
        k.testBit j.val := by
  obtain ⟨k, _, hk1, hkn, hf1, hf2, hf3⟩ := exists_glv_bit_witness j hj
  exact (glv_rectangle_obstruction (fun m => m.testBit j.val) hk1 hkn hf1 hf2 hf3).2 P₀ w_sign θ

/-- **255-of-256 Output Bits Cannot Be Computed by ANY Depth-1 `TC⁰` Circuit on Compressed
257-Bit `secp256k1` (`TC0Circuit 257 1`):** -/
theorem secp256k1_all_bits_ne_one_compressed_not_in_TC0_depth1
    (j : Fin 256) (hj : j.val ≠ 1) (C : TC0Circuit 257 1) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      C.eval (encodeCompressedSecp k) = k.testBit j.val := by
  intro hcomp
  obtain ⟨w, θ, hLTF⟩ := tc0_depth1_eq_LTF C
  refine secp256k1_all_bits_ne_one_compressed_requires_sign_x_interaction j hj
    (fun xb => ∑ i : Fin 256, if xb i then w i.castSucc else 0) (w ⟨256, by decide⟩) θ ?_
  intro k hk
  have h := hcomp k hk
  rw [hLTF] at h
  unfold evalLTF at h
  rw [Fin.sum_univ_castSucc] at h
  exact h

/-- **Exact Sharpness of `j ≠ 1` (`secp256k1_bit1_negation_invariant`):**
Because Bitcoin's group order `Secp256k1.n = 0x...4141 ≡ 1 (mod 4)`, bit `1` of the private key is
IDENTICALLY invariant under point negation `k ↦ n - k` for every `k ∈ Icc 1 (n - 1)`! -/
theorem secp256k1_bit1_negation_invariant {k : ℕ} (_hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    (Secp256k1.n - k).testBit 1 = k.testBit 1 := by
  have hn4 : Secp256k1.n % 4 = 1 := by decide
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_one]
  exact decide_eq_decide.mpr (by omega)

/-- **Positive Converse at `j = 1` (`secp256k1_bit1_computable_by_x_only_ptf`):**
Consequently, `j = 1` IS computable by an `x`-only threshold function `decide (1 ≤ P₀(x_bits))`
with ZERO `y`-interaction (`w_sign = 0`, `P_y = 0`), proving that `j.val ≠ 1` is the exact
necessary-and-sufficient boundary across all 256 private-key bits of Bitcoin's `secp256k1`! -/
theorem secp256k1_bit1_computable_by_x_only_ptf :
    ∃ P₀ : (Fin 256 → Bool) → ℤ,
      ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        decide (1 ≤ P₀ (compressedXBits k)) = k.testBit 1 := by
  classical
  let P₀ : (Fin 256 → Bool) → ℤ := fun xb =>
    if ∃ m ∈ Finset.Icc 1 (Secp256k1.n - 1), compressedXBits m = xb ∧ m.testBit 1 = true then 1
    else 0
  refine ⟨P₀, fun k hk => ?_⟩
  have hki := Finset.mem_Icc.mp hk
  have hn1 : 1 < Secp256k1.n := by decide
  have hkn : k < Secp256k1.n := by omega
  have hiff : (∃ m ∈ Finset.Icc 1 (Secp256k1.n - 1),
      compressedXBits m = compressedXBits k ∧ m.testBit 1 = true) ↔ k.testBit 1 = true := by
    constructor
    · rintro ⟨m, hm, hx_eq, hbit⟩
      have hmi := Finset.mem_Icc.mp hm
      have hmn : m < Secp256k1.n := by omega
      -- Equal `compressedXBits` implies `m = k` or `m = n - k`!
      have hcase : m = k ∨ m = Secp256k1.n - k := by
        by_cases hsign : compressedSignBit m = compressedSignBit k
        · left
          apply encodeCompressedSecp_injOn hm hk
          funext i
          cases i using Fin.lastCases with
          | last => exact hsign
          | cast j => exact congrFun hx_eq j
        · right
          have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          apply encodeCompressedSecp_injOn hm hnk_mem
          funext i
          cases i using Fin.lastCases with
          | last =>
              change compressedSignBit m = compressedSignBit (Secp256k1.n - k)
              rw [compressedSignBit_neg hki.1 hkn]
              cases hsm : compressedSignBit m <;> cases hsk : compressedSignBit k <;> simp_all
          | cast j =>
              change compressedXBits m j = compressedXBits (Secp256k1.n - k) j
              rw [compressedXBits_neg hki.1 hkn]
              exact congrFun hx_eq j
      rcases hcase with rfl | rfl
      · exact hbit
      · rwa [secp256k1_bit1_negation_invariant hki.1 hkn] at hbit
    · intro hbit
      exact ⟨k, hk, rfl, hbit⟩
  by_cases h : k.testBit 1 = true
  · have hP0 : P₀ (compressedXBits k) = 1 := by
      dsimp only [P₀]
      split_ifs with hex
      · rfl
      · exact absurd (hiff.mpr h) hex
    rw [h]
    exact decide_eq_true (by rw [hP0])
  · have hf : k.testBit 1 = false := Bool.eq_false_iff.mpr h
    have hP0 : P₀ (compressedXBits k) = 0 := by
      dsimp only [P₀]
      split_ifs with hex
      · exact absurd (hiff.mp hex) h
      · rfl
    rw [hf]
    exact decide_eq_false (by rw [hP0]; decide)

/-! ## 4. General PTF Discrete Derivative & Degree-Reduction Theorem -/

/-- Negation-invariant sign-flip orientation label of scalar `k`: `true` iff `y`-parity equals
scalar parity (`k % 2 = 1`). Any PTF `P(x_bits, y_par)` computing `lsb(k)` MUST have its
sign-flip derivative `ΔP(x) := P(x, true) - P(x, false)` strictly positive when `signFlipLabel k =
true` and strictly negative when `signFlipLabel k = false`! -/
noncomputable def signFlipLabel (k : ℕ) : Bool :=
  compressedSignBit k == decide (k % 2 = 1)

theorem signFlipLabel_neg {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n) :
    signFlipLabel (Secp256k1.n - k) = signFlipLabel k := by
  unfold signFlipLabel
  rw [compressedSignBit_neg hk1 hkn, secp256k1_lsb_negation_flip hk1 hkn]
  cases compressedSignBit k <;> cases decide (k % 2 = 1) <;> rfl

/-- **General Sign-Flip Derivative Separation (`general_derivative_sign_separation`):**
For ANY unrestricted function `P : (Fin 256 → Bool) → Bool → ℤ` and threshold `θ : ℤ` computing
`secp256k1` `lsb(k)` on `Icc 1 (n - 1)`, the discrete `y`-parity derivative
`ΔP(x) := P x true - P x false` strictly sign-separates `signFlipLabel`:
* `signFlipLabel k = true  → 0 < ΔP (compressedXBits k)`
* `signFlipLabel k = false → ΔP (compressedXBits k) < 0`
* `decide (0 ≤ ΔP (compressedXBits k)) = signFlipLabel k`. -/
theorem general_derivative_sign_separation
    (P : (Fin 256 → Bool) → Bool → ℤ) (θ : ℤ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P (compressedXBits k) (compressedSignBit k)) = decide (k % 2 = 1))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (Secp256k1.n - 1)) :
    (signFlipLabel k = true → 0 < P (compressedXBits k) true - P (compressedXBits k) false) ∧
    (signFlipLabel k = false → P (compressedXBits k) true - P (compressedXBits k) false < 0) ∧
    decide (0 ≤ P (compressedXBits k) true - P (compressedXBits k) false) = signFlipLabel k := by
  have hki := Finset.mem_Icc.mp hk
  have hn1 : 1 < Secp256k1.n := by decide
  have hkn : k < Secp256k1.n := by omega
  have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hk_eq := hcomp k hk
  have hnk_eq := hcomp (Secp256k1.n - k) hnk_mem
  rw [compressedXBits_neg hki.1 hkn, compressedSignBit_neg hki.1 hkn,
    secp256k1_lsb_negation_flip hki.1 hkn] at hnk_eq
  have hpos : signFlipLabel k = true →
      0 < P (compressedXBits k) true - P (compressedXBits k) false := by
    intro hsf
    unfold signFlipLabel at hsf
    cases hs : compressedSignBit k <;> cases hl : decide (k % 2 = 1)
    · rw [hs, hl] at hk_eq hnk_eq
      have h1 : ¬ (θ ≤ P (compressedXBits k) false) := of_decide_eq_false hk_eq
      have h2 : θ ≤ P (compressedXBits k) true := of_decide_eq_true (by simpa using hnk_eq)
      omega
    · rw [hs, hl] at hsf; simp at hsf
    · rw [hs, hl] at hsf; simp at hsf
    · rw [hs, hl] at hk_eq hnk_eq
      have h1 : θ ≤ P (compressedXBits k) true := of_decide_eq_true hk_eq
      have h2 : ¬ (θ ≤ P (compressedXBits k) false) := of_decide_eq_false (by simpa using hnk_eq)
      omega
  have hneg : signFlipLabel k = false →
      P (compressedXBits k) true - P (compressedXBits k) false < 0 := by
    intro hsf
    unfold signFlipLabel at hsf
    cases hs : compressedSignBit k <;> cases hl : decide (k % 2 = 1)
    · rw [hs, hl] at hsf; simp at hsf
    · rw [hs, hl] at hk_eq hnk_eq
      have h1 : θ ≤ P (compressedXBits k) false := of_decide_eq_true hk_eq
      have h2 : ¬ (θ ≤ P (compressedXBits k) true) := of_decide_eq_false (by simpa using hnk_eq)
      omega
    · rw [hs, hl] at hk_eq hnk_eq
      have h1 : ¬ (θ ≤ P (compressedXBits k) true) := of_decide_eq_false hk_eq
      have h2 : θ ≤ P (compressedXBits k) false := of_decide_eq_true (by simpa using hnk_eq)
      omega
    · rw [hs, hl] at hsf; simp at hsf
  refine ⟨hpos, hneg, ?_⟩
  cases hsf : signFlipLabel k
  · exact decide_eq_false (by have := hneg hsf; omega)
  · exact decide_eq_true (by have := hpos hsf; omega)

/-- Exact algebraic discrete derivative of `P : MvPolynomial (Fin (n + 1)) ℤ` with respect to its
last coordinate `Fin.last n`:
`polyDiffLast P (x₀, ..., x_{n-1}) := P(x₀, ..., x_{n-1}, 1) - P(x₀, ..., x_{n-1}, 0)`. -/
noncomputable def polyDiffLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) ℤ) MvPolynomial.X 1) P -
  MvPolynomial.aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) ℤ) MvPolynomial.X 0) P

theorem eval_polyDiffLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℤ) (x : Fin n → Bool) :
    (polyDiffLast P).eval (fun i => boolToInt (x i)) =
      P.eval (fun j => boolToInt (Fin.snoc (α := fun _ => Bool) x true j)) -
      P.eval (fun j => boolToInt (Fin.snoc (α := fun _ => Bool) x false j)) := by
  unfold polyDiffLast
  rw [map_sub]
  have hcomp : ∀ (b : Bool) (v : MvPolynomial (Fin n) ℤ),
      v.eval (fun i => boolToInt (x i)) = boolToInt b →
      (MvPolynomial.aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) ℤ) MvPolynomial.X v) P).eval
        (fun i => boolToInt (x i)) =
        P.eval (fun j => boolToInt (Fin.snoc (α := fun _ => Bool) x b j)) := by
    intro b v hv
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p j ihp =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ihp]
        congr 1
        cases j using Fin.lastCases with
        | last => simp [hv]
        | cast i => simp
  rw [hcomp true 1 (by simp [boolToInt]), hcomp false 0 (by simp [boolToInt])]

/-- **Exact Degree Drop of `polyDiffLast` (`totalDegree_polyDiffLast_le`):**
For EVERY polynomial `P : MvPolynomial (Fin (n + 1)) ℤ`,
`(polyDiffLast P).totalDegree ≤ P.totalDegree - 1`! Every monomial independent of `Fin.last n`
cancels identically, and every monomial divisible by `X (Fin.last n)` loses at least `1` from its
total degree. -/
theorem totalDegree_polyDiffLast_le {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℤ) :
    (polyDiffLast P).totalDegree ≤ P.totalDegree - 1 := by
  have hmon : ∀ (s : Fin (n + 1) →₀ ℕ) (a : ℤ),
      (polyDiffLast (MvPolynomial.monomial s a)).totalDegree ≤ s.sum (fun _ k => k) - 1 := by
    intro s a
    let s' : Fin n →₀ ℕ := s.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn
    have hprod_cast : ∀ (v : MvPolynomial (Fin n) ℤ),
        (∏ j : Fin (n + 1),
          (Fin.snoc (α := fun _ => MvPolynomial (Fin n) ℤ) MvPolynomial.X v j) ^ s j) =
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ s' i) *
            v ^ s (Fin.last n) := by
      intro v
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [s']
      · simp
    have haeval_mon : ∀ (v : MvPolynomial (Fin n) ℤ),
        MvPolynomial.aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) ℤ) MvPolynomial.X v)
          (MvPolynomial.monomial s a) =
        MvPolynomial.monomial s' a * v ^ s (Fin.last n) := by
      intro v
      rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.prod_fintype,
        Finsupp.prod_fintype, hprod_cast v]
      · simp only [eq_intCast, mul_assoc]
      · intro i; simp
      · intro j; simp
    unfold polyDiffLast
    rw [haeval_mon 1, haeval_mon 0]
    by_cases hlast : s (Fin.last n) = 0
    · rw [hlast, pow_zero, pow_zero, sub_self, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · rw [one_pow, mul_one, zero_pow hlast, mul_zero, sub_zero]
      refine le_trans (MvPolynomial.totalDegree_monomial_le s' a) ?_
      have hsum_eq : s.sum (fun _ k => k) = s'.sum (fun _ k => k) + s (Fin.last n) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Fin.sum_univ_castSucc]
        rfl
      have hsid : s'.sum (fun _ => id) = s'.sum (fun _ k => k) := rfl
      rw [hsid]
      omega
  have hsum_deg : ∀ (S : Finset (Fin (n + 1) →₀ ℕ)) (f : (Fin (n + 1) →₀ ℕ) → MvPolynomial (Fin n) ℤ)
      (B : ℕ), (∀ s ∈ S, (f s).totalDegree ≤ B) → (∑ s ∈ S, f s).totalDegree ≤ B := by
    classical
    intro S f B
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
        intro hall
        rw [Finset.sum_insert ha]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact hall a (Finset.mem_insert_self a s)
        · exact ih (fun x hx => hall x (Finset.mem_insert_of_mem hx))
  conv_lhs => rw [P.as_sum]
  unfold polyDiffLast
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine hsum_deg P.support _ (P.totalDegree - 1) fun s hs => ?_
  exact le_trans (hmon s (P.coeff s)) (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree hs) 1)

private theorem encodeCompressedSecp_eq_snoc (k : ℕ) :
    encodeCompressedSecp k =
      Fin.snoc (α := fun _ => Bool) (compressedXBits k) (compressedSignBit k) := by
  funext j
  cases j using Fin.lastCases with
  | last => rfl
  | cast i => simp [compressedXBits]

/-- **PTF Degree-Reduction Theorem (`ptf_derivative_sign_separation`):**
If ANY polynomial `P : MvPolynomial (Fin 257) ℤ` of total degree `≤ d` (`d ≥ 1`) with threshold
`θ : ℤ` computes `secp256k1` `lsb(k)` on `Icc 1 (n - 1)`, then its discrete `y`-parity derivative
`ΔP := polyDiffLast P : MvPolynomial (Fin 256) ℤ` has total degree **`≤ d - 1`** AND strictly
sign-separates `signFlipLabel` across all `k ∈ Icc 1 (n - 1)`! -/
theorem ptf_derivative_sign_separation {d : ℕ}
    (P : MvPolynomial (Fin 257) ℤ) (hdeg : P.totalDegree ≤ d) (θ : ℤ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalPTF P θ (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    (polyDiffLast P).totalDegree ≤ d - 1 ∧
    ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      (signFlipLabel k = true →
        0 < (polyDiffLast P).eval (fun i => boolToInt (compressedXBits k i))) ∧
      (signFlipLabel k = false →
        (polyDiffLast P).eval (fun i => boolToInt (compressedXBits k i)) < 0) ∧
      evalPTF (polyDiffLast P) 0 (compressedXBits k) = signFlipLabel k := by
  refine ⟨le_trans (totalDegree_polyDiffLast_le P) (Nat.sub_le_sub_right hdeg 1), ?_⟩
  let Pfun : (Fin 256 → Bool) → Bool → ℤ := fun xb b =>
    P.eval (fun j => boolToInt (Fin.snoc (α := fun _ => Bool) xb b j))
  have hcomp' : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ Pfun (compressedXBits k) (compressedSignBit k)) = decide (k % 2 = 1) := by
    intro k hk
    have h := hcomp k hk
    unfold evalPTF at h
    rwa [encodeCompressedSecp_eq_snoc k] at h
  intro k hk
  have hsep := general_derivative_sign_separation Pfun θ hcomp' hk
  have hev := eval_polyDiffLast P (compressedXBits k)
  simpa only [Pfun, evalPTF, ← hev] using hsep

/-! ## 5. Kernel-Verified 258-Point Farkas Certificate: Degree-2 PTF Impossibility (`deg ≥ 3`)
       & Support-`≥ 3` `y`-Parity Interaction Floor -/

/-- 258 kernel-verified `secp256k1` witnesses `(k, ax, ay, u)` (`1 ≤ k < 1024`, `k • G = (ax, ay)`,
strictly increasing `k`, strictly positive 603-bit integer Farkas weights `u`) certifying that
NO linear threshold function over the 256 `x`-coordinate bits can separate `signFlipLabel` — hence
NO degree-`≤ 2` PTF (nor any `P₀(x) + b₂₅₆ · (w₀ + ∑ wᵢ xᵢ)` with arbitrary degree-`256` `P₀`)
can compute Bitcoin's `secp256k1` private-key `lsb(k)`! -/
private def deg2Cert : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (1,
     0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
     0x34A71D478E1F6C8F75BE2533A15B70C5A39E11F29CF99C3570BAD38E6D45EA8831D592C2E459FD4E22EE71BE48908801322FD49531CDB880F4F1AD7ADE34235E14D9F1BD0187944F73D2C45),
    (2,
     0xC6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5,
     0x1AE168FEA63DC339A3C58419466CEAEEF7F632653266D0E1236431A950CFE52A,
     0x48E23FF32ACC60D74613A7068302E17D053AEBE3BC809DAD82B58016DDC49E9D4789E938B7A95B72484FA0CE390EAA0FB6A5BB0C25B2778559626210FB8386D79F68B7FA2B22A7338B24E),
    (3,
     0xF9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9,
     0x388F7B0F632DE8140FE337E62A37F3566500A99934C2231B6CB9FD7584B8E672,
     0x4D6917422E02C698387A7D74155B17F5D6144C99908419AE890672AECF4A3FEC1BC19EA60FC32F4CF22CB6E9E7B563A92CCE9FBF3D757C2FEF12039A50EDE5D0AECBC972D4CB37E6C3FEC0),
    (4,
     0xE493DBF1C10D80F3581E4904930B1404CC6C13900EE0758474FA94ABE8C4CD13,
     0x51ED993EA0D455B75642E2098EA51448D967AE33BFBDFE40CFE97BDC47739922,
     0xA0B42F639A1A2EC32AEAB6DDA6232C3784FA9224358C5F8FE3E0CCED46F9F61E89D496FC549CBD7B6BE402B8BD0D33AF96DFC8D3A8E6AA1259753023C3982EADD2B20D66F45DCBAC2E4AD9),
    (7,
     0x5CBDF0646E5DB4EAA398F365F2EA7A0E3D419B7E0330E39CE92BDDEDCAC4F9BC,
     0x6AEBCA40BA255960A3178D6D861A54DBA813D0B813FDE7B5A5082628087264DA,
     0xF8BB7FD3218A672726998CA98B84EE9F7AAE5EDA4CBC911D52E4279F98A92648695289417163E28BF65A9FC09D718B8DC84D32ADB222E18C9E589199942A791C3F3ABACA7B8DDF6544E3B),
    (9,
     0xACD484E2F0C7F65309AD178A9F559ABDE09796974C57E714C35F110DFC27CCBE,
     0xCC338921B0A7D9FD64380971763B61E9ADD888A4375F8E0F05CC262AC64F9C37,
     0x1168E555CD305D616F5F584D3FD57B448C54A37A96A531C432417B03421D0936BB4C42DCB66C137C1265937EB9A073C349B6C877210E767D22B04ED3AD545E85E8CFD9401FE82B79BDBC6B0),
    (10,
     0xA0434D9E47F3C86235477C7B1AE6AE5D3442D49B1943C2B752A68E2A47E247C7,
     0x893ABA425419BC27A3B6C7E693A24C696F794C2ED877A1593CBEE53B037368D7,
     0xCF82D767E56328563959A887F628F304E1B29349ABB935B9987B30ABE8D2BB71D7DDC88D73B5830E66E53AECAA04DFA68952AC49B3AA89C7D41C352ED6B9ECFBD2647E8D312BE63166FA3F),
    (11,
     0x774AE7F858A9411E5EF4246B70C65AAC5649980BE5C17891BBEC17895DA008CB,
     0xD984A032EB6B5E190243DD56D7B7B365372DB1E2DFF9D6A8301D74C9C953C61B,
     0x167648D1BBC7BF1CE59591ED117762B74EBF59DB65F067B4729DA9129B558A9448D82265C80C19A8380C7DAFCA30432E6C659E75CC016F8B249B769BE9E3213B47574124525AF3FCB98C071),
    (12,
     0xD01115D548E7561B15C38F004D734633687CF4419620095BC5B0F47070AFE85A,
     0xA9F34FFDC815E0D7A8B64537E17BD81579238C5DD9A86D526B051B13F4062327,
     0x4356B673D48FAD3A73DD83F2B0F5350CCE921EC8BBD57408FC5D45A2300632F011A7A8EF443530934CA1C7102FD9282892FB3DDC855B8658EBCF098D0F2F2D36636C8487CE577D7D94C9D3),
    (15,
     0xD7924D4F7D43EA965A465AE3095FF41131E5946F3C85F79E44ADBCF8E27E080E,
     0x581E2872A86C72A683842EC228CC6DEFEA40AF2BD896D3A5C504DC9FF6A26B58,
     0x3E6BDB51D1FC2F02E1E066E986F68CD18596C75ACD8A61B16BC65965D5E73150F614C26432314C1FCED3F4D386031EF911335CD969A34661670787A8C4A7DCF2FA54A48072EDDD3AF2DE26),
    (16,
     0xE60FCE93B59E9EC53011AABC21C23E97B2A31369B87A5AE9C44EE89E2A6DEC0A,
     0xF7E3507399E595929DB99F34F57937101296891E44D23F0BE1F32CCE69616821,
     0x2576367BC007162983C5DB4CA56D4ABC84FCD57F50EB27959AD34E6EEC0AD0569CDD1A53602146D70074EDA393DD6CA194049DF4DF62AEDDD3CB1F95EC85D5FE7568574746B46C3BDE2DE8),
    (19,
     0x2B4EA0A797A443D293EF5CFF444F4979F06ACFEBD7E86D277475656138385B6C,
     0x85E89BC037945D93B343083B5A1C86131A01F60C50269763B570C854E5C09B7A,
     0xD4CE7BB5C8D2DA93780E17CE05CD9A1E2A720D50FDC80960D69598A693A75E01FD92B8FD46A19FCBBE139477C94D327682ACEE4ED7B6F79178814249210621DE8CF85E3FC5999EC7BC1579),
    (20,
     0x4CE119C96E2FA357200B559B2F7DD5A5F02D5290AFF74B03F3E471B273211C97,
     0x12BA26DCB10EC1625DA61FA10A844C676162948271D96967450288EE9233DC3A,
     0xB8C0B0E87DDF253293C98870AE23FC8FB8C37448BCEEB59F03BB4D8C484F1C121236D304723F2CF30D442184B803F7624A9C6C1A5A6D55613567D133733CA3DA68173BB4F0F4A8F5F6553),
    (23,
     0x2FA2104D6B38D11B0230010559879124E42AB8DFEFF5FF29DC9CDADD4ECACC3F,
     0x02DE1068295DD865B64569335BD5DD80181D70ECFC882648423BA76B532B7D67,
     0x347A700AB099FCEF50464C01D130F0A8CE1D187EC993A2E524CB4FF2971519A1D4451650057609D8772CFB422B2AC35FE1693B8F3EE51C3F603BC58B4322C101D7C9CD6F6EA169F4858A791),
    (29,
     0xC44D12C7065D812E8ACF28D7CBB19F9011ECD9E9FDF281B0E6A3B5E87D22E7DB,
     0x2119A460CE326CDC76C45926C982FDAC0E106E861EDF61C5A039063F0E0E6482,
     0xC00FFD755D8BA517F79790318C32C8F5A24463C4F50BA4713884A9D12FFAAAE555EA21C76FC05C9FF0ED7664710224734922D7A760638193CD2A786063E2C2AC655991F73FE68D93BC6),
    (30,
     0x6D2B085E9E382ED10B69FC311A03F8641CCFFF21574DE0927513A49D9A688A00,
     0xACB82EB93309AD1CC739DDFA33604A83776238AA0BD5FF248DBAC47A17F388FB,
     0x1BE65BCE810B89CAB836B7CE88C9D7685EB31C22EC09AF10F72E4FA2205BD6BD456B8D0A5EDAAB84C918D6BB0A0EEF3A9664543B2CCFCD45F0574D06F8A945F829A24CB544ED6A5CE6DB19),
    (32,
     0xD30199D74FB5A22D47B6E054E2F378CEDACFFCB89904A61D75D0DBD407143E65,
     0x95038D9D0AE3D5C3B3D6DEC9E98380651F760CC364ED819605B3FF1F24106AB9,
     0x13BE2344184E3E26F748540032B9241BE804B43DB04B15C6DEF5EF721E5E77D0C4813129099E0A8FF7D1D99EF66122C29AD95394CEB0BCA9AF2133F72DF0F1978E58E170203DCF058042B9),
    (34,
     0x1BE68A5A028F2601D0E80D468C344BA331D611B96C358B6032E8B4DA0547FC11,
     0xBEBC47511ADE7308B3CA6265F9400779C076329C75146BC6FF1822F5D1F30E79,
     0x691B1E71E5AFE03F9A8C0269E29F6B3B06D74AC8A3EA0CC8E3A4A358258FA9326C01DEB2B98985C2E09F6919A92FE8FC72E5172D4C94AA40C96D2281AA8841EE149DBF985E7FD98E176343),
    (35,
     0x605BDB019981718B986D0F07E834CB0D9DEB8360FFB7F61DF982345EF27A7479,
     0x02972D2DE4F8D20681A78D93EC96FE23C26BFAE84FB14DB43B01E1E9056B8C49,
     0x1C131D12BAF42ACB6A43C9760C7710401D94B68B11BD86FB24D3BCA02568412B3546FA374A222BBBD1B6E3998CA47A840559DF646B02DB517A9EBBB814D716F875B1077E7716EDB913CE34F),
    (38,
     0xB699A30E6E184CDFA88AC16C7D80BFFD38E2E1FC705821EA69CD5FDF1691FFF7,
     0xD505700C51D860CE5A096EE637EBED3BD9D7268126C76A16B745BC318A51AB04,
     0x1419D1E75629D2D5C11DCECDCBE1E4F5A48CFF9D23D3C9C640633325E03C162248F1A1E9FEAF21DD4B232612D91CACD7CC6BF9F1BE24EDEBEE3DE0D53F9C71578E8523AA92EAB0ECC5131AF),
    (39,
     0x80C60AD0040F27DADE5B4B06C408E56B2C50E9F56B9B8B425E555C2F86308B6F,
     0x1C38303F1CC5C30F26E66BAD7FE72F70A65EED4CBE7024EB1AA01F56430BD57A,
     0x652837CF0D44EA535516B247303377ED36CE822D834ADC666CB8A56D1F46258487605AB8AE0279EBC5C07CA637283BF75C8D86C6806D2C6B098145B4CA85B0B05E09C068EF90D2E020D8B9),
    (45,
     0x049370A4B5F43412EA25F514E8ECDAD05266115E4A7ECB1387231808F8B45963,
     0x758F3F41AFD6ED428B3081B0512FD62A54C3F3AFBB5B6764B653052A12949C9A,
     0x27528A06E5A0319E5FB3501BBD193E0334206508C010162BA70724956A598AD2442A9242FBA657823A56D949071A597681F17FFBFB9A2F83ADE7383617CD5753811915B0281AFE67573FD03),
    (46,
     0xF8B0B03D44112259F903B3D100E3950D980FDDE9C7E85701C16BAEDC90235717,
     0xBD8E9DC301D9ADC96BE1883B362F123BD0A986928AC79972517AB5C246242203,
     0x22923C4782EFAEDF66185EE5072D27838E3D8A07353C9ADAB37100EB745CF5E963D7FD524027DE2799CB4051370293CB8E3D34F58B6ADD9A4203126A9F818D57809CAD19B5636A50DC0824C),
    (49,
     0xF2DAC991CC4CE4B9EA44887E5C7C0BCE58C80074AB9D4DBAEB28531B7739F530,
     0xE0DEDC9B3B2F8DAD4DA1F32DEC2531DF9EB5FBEB0598E4FD1A117DBA703A3C37,
     0xFCDA44CCE2A39BCFCEB56A7266C5943B57D87ECFABF8289ABD4CD552A36BC925C4249C1AECB3458D46DB0A6D0E48703F96378090D62F0F331FCEF018CA56FF8BA3BBC87068C7F2CFF9129),
    (57,
     0x2600CA4B282CB986F85D0F1709979D8B44A09C07CB86D7C124497BC86F082120,
     0x4119B88753C15BD6A693B03FCDDBB45D5AC6BE74AB5F0EF44B0BE9475A7E4B40,
     0x49FEBE943CE2883B5908583ABD39659D91B3EF60B049CE0BF08256A0C3D364FF4442677C954F025F874AE33EB9B562A97A169D5CB2807090A1ACC345CC55A16B533C7158974565D11EF06A3),
    (66,
     0x079264C4B4BFCD7FE3A7B7B92B6C439F3A5B3ABCD29189BF7B54D781FF03D722,
     0x6F6F0E0784EADA9F92999EE9C438D47EAA2C8068F1845197E3071C74B063C5E1,
     0x13346417B4AAA3EE20C6EC8EB986FD7E8893211CB17EBA1A263F27619043BDD65A6B3EEA895E7F56BD42330F6D588017BDEABF276F522C7756216D83F0B998314B74F3A4B69FA145E44C60),
    (68,
     0x70E6B44A2AC6083AB673BACB5CB7CA554B795B416E702C1C980BB7B87C78B8E9,
     0x49BA3203048E06D84173867AB5324BE40A0D0E6436DA16754FF98B2AAE170CF8,
     0x3D085B83A73C9FD352C2ECC3F10FB4AC645E33D49A89A0E243485A53BE7CCB7B4C7B58D05E229FA579EEB71829D8B52D64AFE3AD24F832777F194FDE45DEFB9610C7E7F0483B4819E76A6D),
    (69,
     0x5EDD5CC23C51E87A497CA815D5DCE0F8AB52554F849ED8995DE64C5F34CE7143,
     0xEFAE9C8DBC14130661E8CEC030C89AD0C13C66C0D17A2905CDC706AB7399A868,
     0x204143ABA95D51A7527D9102A0C3B6DF68FCE70B97033F23AE2318EAEF52D882CBA70CEA0B3332E5A11AF4B8BB03A8D78B2A3C5E2EAA8A12897E596FE9BBC646FB3FCC7EF127D01375A778B),
    (71,
     0x290798C2B6476830DA12FE02287E9E777AA3FBA1C355B17A722D362F84614FBA,
     0xE38DA76DCD440621988D00BCF79AF25D5B29C094DB2A23146D003AFD41943E7A,
     0x274F919839468BCEDCB0AD326EB5BFECB4AC803F9B79EC97465A9084B35DA546C0D0BB772760206AEC5966DF8E24D746C6C9284CD36D9A959BEF46160AA94BE92E0BC4CAD2BB2A63020E),
    (72,
     0xA8F2C94E19D9D829ECB4B17F84F42D8C1E988D693DF4A1FB659032865FF5154C,
     0x3F1D72D253A01DFC462E21F336A8971DFAD3DA15D691EFA4F9DDC14E86BE1EBF,
     0x1CC06D355106EADDAF1A4DD0CF8AEDF898452F399F5126DDA42224ACBF73A1597CC254521529BC935E410CDC5416116520B16149A39925D0B79493D8B800FCC006B2FD0AFA04F8595335797),
    (74,
     0x2773840FCF4E9E459C052CEBBFBB7E9DFD6B072C4FBB8D476E37B93C5C478840,
     0xCC26479830E1037074EAA876AA416CF59AFD48BBC2A2CFB49D3A95324E543C49,
     0x2743EE5041C49E7B10BFB2B3AE45A79C1F09ED883C28DE6570134E27F1D3C3AE58578EC895EEE5D4175328A6D2C1FBB79490C2F6C3E69ADC4716A157BDB7D88FD5782E96200A0F948222542),
    (76,
     0x96516A8F65774275278D0D7420A88DF0AC44BD64C7BAE07C3FE397C5B3300B23,
     0xBDACD9A05FB9FB73108C0A99D567FBA9B2F75AB36207E1557F6BF255F1337FF0,
     0xBDB019701BB19A395D74EDDC8173D13BF43FED9AF88E52366F97C015367C1BA594D103951AC62BE2EA2B6326AE89FEB8E20BBBB488F282D41170FDE54681D2CA297A5232008CB347B79322),
    (77,
     0x59DBF46F8C94759BA21277C33784F41645F7B44F6C596A58CE92E666191ABE3E,
     0xC534AD44175FBC300F4EA6CE648309A042CE739A7919798CD85E216C4A307F6E,
     0x27EC8CF94A0DDBDE48746587A01564455E3D5B06D24349F9D9529F848A4C8019F0EDECB8A57CDACD616A9CA7CA015FBE524A152D451E3F4EE4DC770A54372898656B84CF05E7CB3ED483BFB),
    (79,
     0xF13ADA95103C4537305E691E74E9A4A8DD647E711A95E73CB62DC6018CFD87B8,
     0xE13817B44EE14DE663BF4BC808341F326949E21A6A75C2570778419BDAF5733D,
     0x18D0603183562DFFC1AE2B6EF73B29C4BA812113A4A6481A47E330B4EE9AE1F4DE0BFD7DCFF4BA2C32803AEF3C71FBFBF53CBC7932F28E7999270B497612DB1D7E730D57228B8923AA214F1),
    (80,
     0xE9623BBEF1BF90EC0D7C744ED34659F010E6E638637161270ECD31E14F87F62E,
     0x38A9743B4BC299E9E0FE953A8EDAA929FE6043C9DD68844E53013EAFA44EE737,
     0x7035CD45F66B0D92D22DF6B49729F0ADC6F93E095B30CD8DB888AB5EF30550BF892864665B29AEDEF08912734099CD65FBB34997CE9AF1280C051E8036D9FE8ACCB375DCCE65552730F814),
    (81,
     0x7754B4FA0E8ACED06D4167A2C59CCA4CDA1869C06EBADFB6488550015A88522C,
     0x30E93E864E669D82224B967C3020B8FA8D1E4E350B6CBCC537A48B57841163A2,
     0x1E616EF79884A731135945BC30CB82395968074DA22AFCF3DA3B532B2077325CE4DB1DBD3E68F1A30188E015582BAC25B1DFBDB67FC8A6049275DC7E7DC04830F6690DAF3956A682A9DD8AF),
    (85,
     0x7962414450C76C1689C7B48F8202EC37FB224CF5AC0BFA1570328A8A3D7C77AB,
     0x100B610EC4FFB4760D5C1FC133EF6F6B12507A051F04AC5760AFA5B29DB83437,
     0xC0B90278015263FA7E1A9093E7ED70A25AEBE032B94E835CE549D5DD86DEFFB6FC79CB49108FA18C69BA7BAB84E120C6DC75A516EB5CB22D3A691E6F809B71144DD7BD7C94B6AD9F4FB95D),
    (89,
     0xD3CC30AD6B483E4BC79CE2C9DD8BC54993E947EB8DF787B442943D3F7B527EAF,
     0x8B378A22D827278D89C5E9BE8F9508AE3C2AD46290358630AFB34DB04EEDE0A4,
     0xF43CA0889174AE85EA733BA063BF12141BD7685272E5AF5FB007175C78DA6811294E295A373086B645B77A1534488D9EA4FA6D22124E344ACB61609134882B27DF215685820EDB17637783),
    (91,
     0x1624D84780732860CE1C78FCBFEFE08B2B29823DB913F6493975BA0FF4847610,
     0x68651CF9B6DA903E0914448C6CD9D4CA896878F5282BE4C8CC06E2A404078575,
     0x117B38861619CB0CCFFA645256EA7F8B5015118B206D5FFB7F8BC096A3588F142F544450C6517161C19D93BD1306EB19DE1F6DB7B20B42D0F2847A94A9D92C6F740262CA58B2FAAC3159FAA),
    (93,
     0x733CE80DA955A8A26902C95633E62A985192474B5AF207DA6DF7B4FD5FC61CD4,
     0xF5435A2BD2BADF7D485A4D8B8DB9FCCE3E1EF8E0201E4578C54673BC1DC5EA1D,
     0x11AD497D8337476699DB5FB7F0A8417A8B3804849571A1BFABBEA7131FB6306256E31D6041B696B1F553783E3B0B6987C3199523236830D0C2576C5268DD659AAB528FC4715F8E822E5660F),
    (104,
     0x1880C9AD32FBB07E1FB52A688D9D6FE6DB0DF90ECD4C9483203F636EE00926DC,
     0xA20C096CF36367BF0B7F1C9750E28AFE99AC0B24E3A90C270E6DB815548473CC,
     0x12AC9A4CBDCCB1B7482F23F5B116A76AEC25A62CADB502998ADDE6BCA6CA27CD1E29836F9CB6F72D570CADD4F793ABDDD568832DD16DF98FA4F28EA06CAB4532AE8F86229EA7F53C0C77A),
    (106,
     0x1FC757D383E4250772310DB34C1E79F3888043B17BCBE91490C7F04F8ACCB725,
     0xB4D0E7EF521C1C819297FF08E74DF0BD9A859739BEA9B37E2F80FD5DC15E76BD,
     0x54D5688FB7FAF5B5777B2D482C3C329B7A8104F8990041CAFADC0BB85B4765B689F563FDE1FB09CFEED96C9D5E0FB14D88F8A0DB7E15BB06DCD85BDAF230D94FE3DAD9085215C55857F798),
    (107,
     0xD7B8740F74A8FBAAB1F683DB8F45DE26543A5490BCA627087236912469A0B448,
     0xFA77968128D9C92EE1010F337AD4717EFF15DB5ED3C049B3411E0315EAA4593B,
     0x1D380CB69779C50C8EBD9A2848233A1138DF7F1F0E9BCA4A69909937514728EFFAE6746F6B974BBDF0F8D3EA45CB09A10584B50CAD921C6481CB9E475F6920431D110D4A4399F591D8A0955),
    (108,
     0x7E660BEDA020E9CC20391CEF85374576853B0F22B8925D5D81C5845BB834C21E,
     0x2D114A5EDB320CC9806527D1DAF1BBB96A8FEDC6F9E8EAD421EAEF2C7208E409,
     0x28BE9DA7B2C32C1B5668547F81CF6A3148678B1BCC0F814E1A88E11C811D1B3BEDC10D36B19FEB17A09E976A7C5C8FA66E0A241CACB1F12B13B9B49D7EC0905A1884E51553BD7EDF63C8A6),
    (112,
     0xBC82DD73E5161DBA0884A36F2080D682FFC274BF62FCA8F9EB0AADF82A8D733C,
     0xE5F28C3A044B1CAC54A9B4BF719F02DFAE93A0BAE73897301E786104F47797F0,
     0x3504F7D2F21B467FCB3DB45A59728438BD77379483A967412F4B096387D41070AB0807F3329E8E695E4BF8E97DDDC64DC9AA303B75296306A82627DD3B067E40748AD00B5866FB9875D56DF),
    (114,
     0xB74F0C165B4A943593CC339096D66AD588D6B130B16695E5BD95EC557A93EAB5,
     0x646FA5B5FCDAD2D3BC306C9B6C15494A90AB454E65E5EC9E3B98E9611F5DC208,
     0xFE482E5BD43A41FB3BCC97BD960DC89CDF5677A9FEEDF5ED95ECDA1ED5BEBBBDB44F7447036D620858B8C8047406E00C15761E41FB3B98246AF89FE426A8AB1077770DDD871ADF25A2DC77),
    (117,
     0xEAA5F980C245F6F038978290AFA70B6BD8855897F98B6AA485B96065D537BD99,
     0xF65F5D3E292C2E0819A528391C994624D784869D7E6EA67FB18041024EDC07DC,
     0x182A682FB39F070738057BC3D3127EE38F39D92A89F3B300FF0019743EFC9DB7F6D4BCF135CCE4481D772DB47DA04C171419BB6535DC54E3E9E7369F11D527785361AF95E4D10E92362C35C),
    (121,
     0x494F4BE219A1A77016DCD838431AEA0001CDC8AE7A6FC688726578D9702857A5,
     0x42242A969283A5F339BA7F075E36BA2AF925CE30D767ED6E55F4B031880D562C,
     0x1B29FC7D2B8885AF8941B06F9BF8AAB8451964CC96166D41DA10028F7661D656E7934195B310FC240522BA004026BFCA2AC090EF0B454E91F12D6133627E05D3218DC4A2AA08F1B3C15B5E2),
    (128,
     0x34FF3BE4033F7A06696C3D09F7D1671CBCF55CD700535655647077456769A24E,
     0x5D9D11623A236C553F6619D89832098C55DF16C3E8F8B6818491067A73CC2F1A,
     0x306EB25DBDC6C4BED41FA8E715C9B352AF70437576FD0EC2A1840BD0EC67A8CAA116B17FBFF91CBCD63F853F78B13E0662CD483FFBDAB15F9C0F15FBBC668141166F112A095F9FBAFB0A2B4),
    (130,
     0x9DDA94404337DB1474E67F1D7052F398A0E70ED205C5E94D6E731B06C6F51CD8,
     0x0065A58128F755AFAE6FAE38ED6D2EC4306A0A11FDD22B0D7D5FA49229D31669,
     0x21E7BC287FD9657F145EE1DD5BF06848DD22EBCFF3E2CF7846F191FAB156F5934566350303929C955C957D20AF248F700BF8D7EDEEA72A0A1CE5247C4A44CE198FD4B4E1268F5AA90833D3B),
    (131,
     0x36E4641A53948FD476C39F8A99FD974E5EC07564B5315D8BF99471BCA0EF2F66,
     0xD2424B1B1ABE4EB8164227B085C9AA9456EA13493FD563E06FD51CF5694C78FC,
     0x8B2B134152C660B8258B0A231B510E15A373BFCA39A05F252084418ABF01F2ADAB8D03D6C07235935E00C4501C09DFADBF798AB214E08295D9A51CA0841F5ED41E62906FFC4BCBCFE1C79),
    (132,
     0x8A93046D22897B40361BCD154301FF4B7ED3C170C45E44D445D2AE2AE38947D7,
     0xB227F7D021263C6F29CA19B9110C315B43DDF472FBB16491E9002DCCB1AF50CE,
     0x4198B0D61BA4BEE850D3C97337F3E944F2E36304DC77DDEC4F3BFA9000AF43F7DC0D211A79D1768AA4F90512C96F5F7377053C1B9A1A98F11AC521492CBF4AD31C5FAEA2FE43A79BB2973E2),
    (133,
     0x0336581EA7BFBBB290C191A2F507A41CF5643842170E914FAEAB27C2C579F726,
     0xEAD12168595FE1BE99252129B6E56B3391F7AB1410CD1E0EF3DCDCABD2FDA224,
     0xBB4625002A871ACA463D16146DF4E208381E875E9D5580E77167629A20941540CC20B8F9B2CD7F269CCAADB68B77CC3CBB1337989477434293EA7D7251123E29C73A5218419599015EC805),
    (134,
     0xD5F66020BDD383A875E8B46DC5A91925F17D3F1F5EEAFB4E2B1F39BEC59B9618,
     0x8F8C3EEC190DF3D111263A75D9328A1C879B9AB8E9B75D4A17C5DE9E6F3AA216,
     0x2FD82FE6283315F97A3D8CA9A01F4D51D6CB782707DAC12060F381544A786B357F3DF6EDDBE93A6835BC4E7FEC4A400EF5241650D32210943FEA7841B47290CD53BF1A0E6070D394BE37DD),
    (137,
     0x1E33F1A746C9C5778133344D9299FCAA20B0938E8ACFF2544BB40284B8C5FB94,
     0x060660257DD11B3AA9C8ED618D24EDFF2306D320F1D03010E33A7D2057F3B3B6,
     0x1E7E2B9BD658D76F0DD42085BFCCF61C1359B9A4AF9BAE694B702A476BC4D39E7D77FEDBD1465A3F9022BBF8BC0346AC44A7302592505B4FCE8A117F8708E11D624DD0BDDD57D67B6F3083E),
    (146,
     0x7B732AF34077F33108A0E679D9EEA6A81CF5E707C8F3050D5DFB298429952152,
     0x17C4D13C535BE360B92FD08559EE2A713E0012F6AF5C01DF8F163904BAD1C7CF,
     0x1BABA6F718489E49C94EBC84873386D80A97A5F025ADEE96579269509ABD14AE70AA43A91BD15EF74F0C44FF7215FC0C93193C4626F7272E174048AEB19425C78BDDB4A61A048639338186D),
    (148,
     0xECC99B0CF89EF1412718197EF17ED0876F02C24FBB10AE46DF051B79DA14B6C3,
     0x04ABCDD05201E8BD598A5284FC790673E7C5F702206DC0E86D5C41A70C1E9FDB,
     0x246B385886C150E096B6E720FBCBCEAFEF7B996C1027D18E7728AAB3B3C4C0C46D13739144551245444FD514848674CFA3CF64CF408AD2B27C3E815A7761B07717492C9C5BF2466749C4482),
    (150,
     0x1F6014569D1203AE0C128AC00A41097609B16386BDE7F857B908EA95E5EEBBEF,
     0x82B83F8D79EC4B865A75A2A70908F483AFE9F96231D1D1C291475348AC0DCE51,
     0x2CBA99AEE6E0F9DB56C7FAA300B10FFE7640B077C729205E8CD072F01FBC0E714DA51C5D1CA191B1225FC54FE53FF71C1024BF6A956D737881F395195BFEDCEE58BA3EC9698AD465C7DA5F2),
    (153,
     0x00E3AE1974566CA06CC516D47E0FB165A674A3DABCFCA15E722F0E3450F45889,
     0x2AEABE7E4531510116217F07BF4D07300DE97E4874F81F533420A72EEB0BD6A4,
     0x5DF017B836E763808C2C02920646AFE9743A0F3D0BD81012C27E6BE159069C15C1BB6EC315811DFFF3DECE7DECBAD4E31E66A3E49F3E6D8A0DFE8A37B1F11CDD83F8C0183BCD3524E5CC1),
    (158,
     0x915050C28C39EBFD36ECBE198E90FE71A53573822A6E94B30F734AFB0A29F390,
     0x51559BE325B4D6D6DE8682090B6EC09887A558DADAE0C580C121316A8DED4293,
     0x57F77F576048C58C0F8E72A16CE12BC1E8250136EE5FC897E04B6EEBB9CA7F1FBA1F616876C80D1FA2D6CABB0AD883B3DB57172E7478603008F318A2A346CF350C451739B0D4312549D152),
    (162,
     0xFBAF4EB5BDF8FE9397A3B8BC51BFA27183FF4AC34A966EB822109700780A7943,
     0x36E7FF517AD79FAB6571DE2ED92BCC048209F6506FE4C0FF52C0BB205D654A9D,
     0x3D5B283EC590D8C12EDF681DF551124A1FC59501221E688E99DE6847BFB61C641FC7870B3D08E79D0FD248D8FC62FD11F2B5CCE8E411C75D6E7B001770CE15CD36C23AB542E9A4C1FF26DE),
    (163,
     0xC533E4F7EA8555AACD9777AC5CAD29B97DD4DEFCCC53EE7EA204119B2889B197,
     0x6F0A256BC5EFDF429A2FB6242F1A43A2D9B925BB4A4B3A26BB8E0F45EB596096,
     0x1E14475E629B24A57D64D955475A9FF91A7E3DD51B284C2570B035B8357C3D647BB23B0C06E97D0E88B2FD8C4B2FBFD3A2C2D32394A2C16BE059EF7E6AB875423656872EDB65EA5321C5630),
    (164,
     0xF62885CE55FF7BE291DD96717159E106B77BEEB53920DB82A218A7BDA715E7BA,
     0x74EB8317416FE8FD656DF2F95983CFF252BFE6A7B0DEAB607EB8538D1DA95407,
     0x747AD0794B7121B4B94E0DA535FED5D79A9123C0E894DF0EC642AB4EE709BFCAA7DADD5A15D062CB4D669E412F4050C683FC702D63338F26288734DBD0641A014FB0E53F136A07CA27DEE1),
    (166,
     0xA5822BD06C673E21B41F30C4EFD7C49109F00C12CDC12C5156835FE50C9D3205,
     0xA3BCD62645CEBA65487708EBEB652D9F19B58FA4588CB4F5B35F4EDA136D08A8,
     0x44EB4EFE7C1622EF1CED77A7629A9B9B9087DEC555B47044C81C9F074A568A9CCB155ADC143959CA900DCE8893222C136D3DAB295D6CCFFA4A557A22D2895F217A590EF3F842C1B4D5E5264),
    (169,
     0x347D6D9A02C48927EBFB86C1359B1CAF130A3C0267D11CE6344B39F99D43CC38,
     0x60EA7F61A353524D1C987F6ECEC92F086D565AB687870CB12689FF1E31C74448,
     0x1FD726D4FE16E1AF797F85655A2B4A7D883F759EE1EA696CFEFC0BD23B326756951100646D4E28419BF703223E60B9A51C596536554BF1D8B9B378DEF658393D89F5CBA2B344544E92AE95A),
    (174,
     0x69317694D15B16C548FC20EC98691ED6838230A85B762E92FA4F1BC1DA40F082,
     0xE39A66553AC9F9D63F5624422BBC0ABCD61A7EC68024807A4DEF01604ED38E14,
     0x135C51B3F734DE2472F3E27A7709ECC2D20553DD252D18C76166DEE7B3B5180616EA55653CAB76AAB12D1ED6473F7009974FE2D9724FFE4F5DE215E1FA3F5793C998993B168798BBD421545),
    (185,
     0x48457524820FA65A4F8D35EB6930857C0032ACC0A4A2DE422233EEDA897612C4,
     0x25A748AB367979D98733C38A1FA1C2E7DC6CC07DB2D60A9AE7A76AAA49BD0F77,
     0x448190D14368B96CE630BE890941B26DA9B5504391AC1A237CD4176C36761674F0226AE761981F716B67E049C86683C407F2EA6404F65921A5485927DB61F1C7D98B80961FBED49629BFB5),
    (188,
     0x296EEF5BDD483AF1EC401A7FA0F5DB8B75A7ADB1B159624075F3D8EF294845F3,
     0x94DE12D051E62940F9A51421B1549BCE2B1DE5B2D1D3BD8CCF85D393D3F2F8BF,
     0x458C591E544E6008971D48279C5B8038E14E0E8525B46EC5A7D2AC423B230083728168C719399EBB4DA7EC8AC2239A282D0D915178BA30071394FB4890E2458756C76C17C9B5848D72BC),
    (189,
     0x6D7EF6B17543F8373C573F44E1F389835D89BCBC6062CED36C82DF83B8FAE859,
     0xCD450EC335438986DFEFA10C57FEA9BCC521A0959B2D80BBF74B190DCA712D10,
     0x2064B89A8B91AE7767B2424171367545CE1C43A8E7BF7256196D86E5899146AF1237CECC5FF4B42AC0B7B4DE9F02DF3D5999A8F68ABC72A31884106E71CEA2E6010C3908D7C7D9249984178),
    (190,
     0x32C001F5785688F62416F0AE4ED51EC85D8DB3A2DC56B8B1E63065B098BBAE2E,
     0xE662B869A22227B3657CC56CF6E46AD1FAC71452A632431FFCFCC8FC7C306316,
     0x77E836BD9E71A782C90EE87589FEF228EA0FB46FE014B32AB50B367DF0DD095DF038963B5AEB0DD34CE00E9CE3F131483E9307F949F559B97BAF34050D317217DF6BE6E28EAD372671AAE6),
    (194,
     0x838ED2EB98F466853B4AB50F6B1030CE1D8742AF3A39049AD0F9CF8031BDC863,
     0x836ED454D94C9199495BA885D9B8B819FC9ADB6C57D54C9CAEE700EA6C6AE32F,
     0x2731DD1A841E184A95E8EC887C8F6C4E14DD015A8E2050BD4913034DAF1ED9BE10DEE1FA2A617D922A442BD6C008FB6CED042775F62175AFD1ACBA1226EA2F3603E9CAD7DB57D151D75D60F),
    (195,
     0x13E87B027D8514D35939F2E6892B19922154596941888336DC3563E3B8DBA942,
     0xFEF5A3C68059A6DEC5D624114BF1E91AAC2B9DA568D6ABEB2570D55646B8ADF1,
     0x318ADF887403B06C3EC5B184F83A94B57CA97091F343A77FB0A7EAD47F85D7EA5BAB1F71C2E74C35D1991F06C718C80DC0D7658EEB26DAFC53AD61A5AEAE017C3C98D1BAACEDA5296057564),
    (205,
     0x52DB0B5384DFBF05BFA9D472D7AE26DFE4B851CECA91B1EBA54263180DA32B63,
     0x0C3B997D050EE5D423EBAF66A6DB9F57B3180C902875679DE924B69D84A7B375,
     0x43462DB3173B6C92D90F6DF6EEDD82E7ED5B358C72CFCA2A434587BB738DF69B2009307594A4000B950F3BE71C7030B222B62F81950B162108B477DCEA7D5F9BE0AE8F9B7F585CB1A45129),
    (211,
     0x5098FF1E1D9F14FB46A210FADA6C903FEF0FB7B4A1DD1D9AC60A0361800B7A00,
     0x09731141D81FC8F8084D37C6E7542006B3EE1B40D60DFE5362A5B132FD17DDC0,
     0x18666CB7EE72E3B1F4B95B22E75895342828636E34A1CE53A690229DDDAD87CF3BAD9A1F22571518CBD09E3F095850ACE9D9AD8D133A8664DE83651B45177671FA0BF826F1D17B807AB471B),
    (213,
     0x32B78C7DE9EE512A72895BE6B9CBEFA6E2F3C4CCCE445C96B9F2C81E2778AD58,
     0xEE1849F513DF71E32EFC3896EE28260C73BB80547AE2275BA497237794C8753C,
     0x3C621712858DEA58207D2ACF8E9D557B7F0FA444ADBE9854E06CFB35CB09652361D9BF8747A388580C21C1DA397A4F556E3DAEDF59AA70957CEDE7419377146E0820CB8A85D92DC993C2B13),
    (214,
     0xB40226A37A1A586D0B360AD75EE73FABAC67947361320882A8F9E0CFB9746ECC,
     0xF7CE91842E49E9D41F8D4A3E21ACE4695226C0D3CF24C4AF48E525620A13060C,
     0x425ED03BE2EED9BFCF2841D266281479259DB5CE5B71903B7C8310B3D035E849EEC6FB664B00099BB697C00DB755B67B2F79CE657A19762A808347059E54C12DDD5547F4CEAB508AD7E1DC),
    (217,
     0x8438447566D4D7BEDADC299496AB357426009A35F235CB141BE0D99CD10AE3A8,
     0xC4E1020916980A4DA5D01AC5E6AD330734EF0D7906631C4F2390426B2EDD791F,
     0x2900554CEA079312063DD7C397454074233FE8DCFA4DB79655E88A2B9DD74908C4ABFF05DE8B57D8F3B8E1ADC16B2F31A0879EBA0728665F52F943E26C3BDFD1ACEA048C4172CB16C88ED5),
    (219,
     0x4162D488B89402039B584C6FC6C308870587D9C46F660B878AB65C82C711D67E,
     0x67163E903236289F776F22C25FB8A3AFC1732F2B84B4E95DBDA47AE5A0852649,
     0x182F4891947401C39C6AE1F2CCAC70D87F3C7019F883F09073C74D82F3D5AC1FA0CFDEECB8289BE1B5FB05E06395F279358E762BE81FC3A1CB6324FEC84002BD249ED57F116BAFA36F1B64F),
    (220,
     0x4B24649AC96F264FD12EF9CA0A34B068F84B6F6249AE3D7DFC9CAA19FF32151E,
     0xC98998BE4C613A7A2AB27141690AB85981C434D346DF5E0C62F3B896E8369787,
     0xC472A354FDD087BCD042DFF6CB1179E5B5B17ACA5397F3956E0BED4DD8EF135381938F40AD0AC80B128213E78DA2656B8678FB942A004914C6539B4005812F7250504C0CCC7D1B272E06FD),
    (221,
     0x3FAD3FA84CAF0F34F0F89BFD2DCF54FC175D767AEC3E50684F3BA4A4BF5F683D,
     0x0CD1BC7CB6CC407BB2F0CA647C718A730CF71872E7D0D2A53FA20EFCDFE61826,
     0x69AC19E638F63D54DDCE2976A3178F74BBF5041F9EBE752475ACE20221AE5529FB40DA2549AFF923BA4710CA28087EB973B226F82F7CFF9621715D1F4C8273DBADCF50520CF10B6E2D141F),
    (224,
     0x08BC89C2F919ED158885C35600844D49890905C79B357322609C45706CE6B514,
     0xD313F3CDD7CDCC16DE776FEC3B5892C1172D3056112776F06F63F4CEA8C95157,
     0x33924E062AA4B1CE22EF7DFC905A6AB3C40CF1A550BB8B3C08D73F269CB8225F917B1375A206BA5D88CF2BB489AF346C1B9C102EADF652D0E9327ACDC40B1E2987AF79B62E098A4B15882D),
    (225,
     0xD32F4DA54ADE74ABB81B815AD1FB3B263D82D6C692714BCFF87D29BD5EE9F08F,
     0xF9429E738B8E53B968E99016C059707782E14F4535359D582FC416910B3EEA87,
     0xA8322C572C6C932D266CA5F4C4E5E585ED994D336BA15AF2DD87A584FF53D7BF528C95CCE181CC2521501CEBCAF086166E2FE61710BA8BD201DB047D0F6C882561FADB2B08225EBB8AD973),
    (232,
     0x7D54261D569C7330A5B943ABDD4A0D7F2FB1F35EA3ADC41F422049A122517961,
     0xB52974A37A1C5E9477559BDC7F1017D1EFDD509A19C63E5663ADD999D2F95BB3,
     0x1578E9D78947A473E03B0296C1CAFC45358107C4E9176F90B8461118E295169CDAA3993893C33352B77F5E8772D1A25F30F0F041FD48215E1C3D24BC00E2BCDA26DC27776BF3E02297C1CA4),
    (233,
     0xB015F8044F5FCBDCF21CA26D6C34FB8197829205C7B7D2A7CB66418C157B112C,
     0xAB8C1E086D04E813744A655B2DF8D5F83B3CDC6FAA3088C1D3AEA1454E3A1D5F,
     0x12FF572739E8616C5A5829FC240370CD5A58834ED42D076FBB2F97CEDE948AD78ABB246DD5D90D5CF4A71A06E8E4BD8A45FA4BF2C83C556750CB83AB011EF3C8762294BF106B37536A8AE65),
    (236,
     0xE485BE3DACCABFAB0E0CA7B596DA918D7F0107D535274C949683BAAB330BFF95,
     0xC4071FD9F1B9028330C621E8AAB586A17C0834F9544168FCDF71E1ABDCFD8FB6,
     0x2601CAF000F170C62ECEF848EEDDB6CB830798F2BC7D8686716337F8E6C878C2783158443265F0DC635741478F140E395CDEBAB01B2CD6E55913FAE38A36BAEB7C95D617E1F48AF04A1A42D),
    (237,
     0xD3AE41047DD7CA065DBF8ED77B992439983005CD72E16D6F996A5316D36966BB,
     0xBD1AEB21AD22EBB22A10F0303417C6D964F8CDD7DF0ACA614B10DC14D125AC46,
     0x442FD984FB700AFEB419E8E262F4108B21FA13A4593A2BFEC15C1E5B0A71710BE54962C382F9247A1DE69C233F939143F7CC55395991AB530FEFE404F721C335503289E6787200970AC828),
    (239,
     0x463E2763D885F958FC66CDD22800F0A487197D0A82E377B49F80AF87C897B065,
     0xBFEFACDB0E5D0FD7DF3A311A94DE062B26B80C61FBC97508B79992671EF7CA7F,
     0x6334DA59995A30A7C47B86BED7583BF67CAF6D823F372812F04FCF15676BA2244161EF91EF46EF4EB8D43CBD9B63BD029BCCD46DF4C94D6C0A6F64FF825652C1C4E006C45CE0E0A54CE0),
    (241,
     0x7985FDFD127C0567C6F53EC1BB63EC3158E597C40BFE747C83CDDFC910641917,
     0x603C12DAF3D9862EF2B25FE1DE289AED24ED291E0EC6708703A5BD567F32ED03,
     0x1614BCB538484B0C9CABA49599AD090B17AE3B85C01AE7B5D241DF09D8288C9532F59F284A7F7FDD2FEF211A312DA981A05978FFF35F2B0654B34BFEFF3632A57368A5846C2FBF05B5749E0),
    (242,
     0x6A843BA43C244F89A8F86C708C25F0E14D8E2DF756EF139DF3ED516ED7C504EF,
     0x63DAD3922E66CDFB58643C3FEB2CFAC6F8CBA1B16A19B8F23112844DCAB0AF01,
     0xDF59A8AC6E3007C44512968DF0170856A2DE01E2AA789487AE212A3882DD31C3B8D639D79667C9D3FF00E07E4B3761F72DFD76FD34CEB6F013F84BEB1FC4612FF6B21C904369A79AD9005D),
    (245,
     0x30682A50703375F602D416664BA19B7FC9BAB42C72747463A71D0896B22F6DA3,
     0x553E04F6B018B4FA6C8F39E7F311D3176290D0E0F19CA73F17714D9977A22FF8,
     0x1C0B42A42E6D6DE80616D1A0CC4C062C2B5C4733443A3EBBE080C7D244626B26136AF200537464E955A044CBCB8B299D1F1B15BA00E61BACB5BC1EB6E5722C7B999C66ECC15766F1CF66AD),
    (248,
     0x22213B78F3DCFBDFEB76CC1731C1BA318B2B0C32F081E206F50618FA7EAF5AA3,
     0xDD81B694EC3A60BAD2A203D8EEDC863FE476ADD5CF7391740D86E5C8718A3051,
     0x1DD9222763746BD33AF9ECBD93AD45193553DDA870556A78811CC323920C2551AA9A5BEBC21B4FB5641A81EAE683CD35F70A87E4EA9C7F2158D834E5297AA68E59ADDFA57E1C2595B7E62D0),
    (249,
     0x176E26989A43C9CFEBA4029C202538C28172E566E3C4FCE7322857F3BE327D66,
     0xED8CC9D04B29EB877D270B4878DC43C19AEFD31F4EEE09EE7B47834C1FA4B1C3,
     0xF4460F1FB7C0BE35F00E64F31495A3FF67D19688449FAC12456E6A6111C1AA1A7253D4AC0E912468F70A5D468C9C821EFEBD66ED2D61A479CAFBBFF29DB8EDA34585673CD32EE0150A55EC),
    (250,
     0x8758A9FD232F0FE9A7AFC8456A40D57BC46E2A586D37641C2D6C77BCAC938F93,
     0x5CC678A31A3B536C0C0AB2C94A8E89E6E22E369309AC3C4E7863AC2A068F7866,
     0xF27AC46F05CCE223208909EDD53085B035F2D8545EB8C3BFD01DA35B572E60C2ABEA8E488B266B89AE6936C172A9707C2F3B43626AA2C0C07C044E0330BC6E5EEC3B34AF89BC054EFE3FF),
    (255,
     0x1B38903A43F7F114ED4500B4EAC7083FDEFECE1CF29C63528D563446F972C180,
     0x4036EDC931A60AE889353F77FD53DE4A2708B26B6F5DA72AD3394119DAF408F9,
     0x42C3C757DEAC6B2AEC36FC2E7DB7FD3F3FC989DC494F5AEDF0535227A41B342B706E692C98440E78BB2CC1191C417872D135B7E7556DC7B776785CD76FDA4F40E506F4BB485F5C732322ED3),
    (256,
     0x8282263212C609D9EA2A6E3E172DE238D8C39CABD5AC1CA10646E23FD5F51508,
     0x11F8A8098557DFE45E8256E830B60ACE62D613AC2F7B17BED31B6EAFF6E26CAF,
     0x1850108ADD27510F8931830A7FDB81CF1738C2B22D8273B76C02A61544ADDB7921AFCCC761186A2410EE386F3A09C5AA94385AFEAC4AFC663A2DEC84F134E2CD6AF0781DDCEA654805C60DC),
    (264,
     0x4A5F2B9F56C13DC77430EE6E589C05E56B71482E30FAAF96C3AF58D3E8E65BC6,
     0x27E8E8AE38C05BCBF49F4F820A9742B932796D75D322C4EFF8068D673A214B38,
     0xCC9A790A883A6A93D470D7AB0C6CA4CEE8DC83AF7179DB64292BA11092A86F26F4FACF51DAB115560ABE761A99C3AB6DFC9420C6A78FA1AB13AC7C53246493B7A08BCFE3F55733107264DE),
    (265,
     0xF1133CBE6BE8BBC8DC8DF2B8D75963C2D40ED616C758CDC84EDBC5EB4899447D,
     0x57FC24472225B23F5714626D8D67D56110BD3A60DD7A16870CBBB893F652F50F,
     0x2D4975E1A9BF70DC3AE511F1612CFA2E585D07F8CDFAD6FF1124E565AB2C7D7156342148EDD1676470FA6B53F12FDD221C76E4B855CC9FA2F6B0AE43025BAFB4157A300AFFB05C3E1404DA),
    (267,
     0x95083E753301BD787F8989C79065BB813F3D69BFF3E425050F4E04175BBE89C0,
     0x844ADB5CE7D10DE94617C73CA77040E4EE4E92E0156B3C70CC593FA494B33482,
     0x28446011C8B5D4EA60FDF08080356ED6E5F20B25CC9B59BA9497D86C28807ED1AFFE6A02DD6CDA08BDE7C037B145861A26AF84485BFB738AE6E47049EDF08E7BE8B297EFB065ED3F6368684),
    (270,
     0xD1E0265AA86AE428C75F9D4D45B2B643C8245D6FFB4BBC43BD6B7CEA1AD3EC49,
     0x7D155E9E6F356436CDEEDA144CC7BBB9F35317B8A2104D985EBD43288FC1B3C0,
     0x291164949A9F734AF5A89B756676799BE2DDD387EF8E0C57009DE5055C802D1AA1CEE353FB84A4AA74A3AB671E5C212F1DA66A9CDBA2C0D500D49ECB2F4FB2976FC59E3DEBD63EBD580B9A9),
    (274,
     0x2290006B8D17B03CFE370EEB9075043EC818A14CEE53F767D44A3A5D1FB1DFA8,
     0x67171E0EA011FE7EB41FBE317B921BAC26B1571282CCEC9298BB807F8098E148,
     0x25A3750EF7A8A9EC08408F707063B24CAE04995DD992E946B5C511462B20243D137C69EC2A376B0066C862444584C864560330249B0D1D89E0151C8254214EC0705556E43B637FE58B7017D),
    (277,
     0x20F18F4C866D8A1CC2A3103317B4AC3189FBF30FF294A75C951473BE45E4F294,
     0x8D6857C9D08EF7B4FD8883363D37BEE70FE8529F7173F58943FCAE81D2D0EA0E,
     0x7EB4B75373FE74BDAFECFBB3E188567F720CF7EF04A9FEFC22BF1A38E27DC9F289767DB78C36F0036C0396B961536CE1D39674D5F9C76D138617FC75F1569BFD9A8A437F8B42055616F46B),
    (282,
     0xBB8A643D0F0C3991EFDB401C11354C5E54F28FA8F3F367E3EF5F2776B40CBED5,
     0x9FFA08D3A62870EDC44B46CD3E96FC2911B8EF2753D15CE22B9F0816CC2FB2CF,
     0x440B44B8694654CAB0AF77CE355F9046AA7B6259B8F9218A3006F90D3337E06769AF909196FF915B684A19C9B70037C8060F6D39AF4C952A8810932C9A5ABF696CA3641372BE668B819618C),
    (291,
     0x9BDF9E67A5D0C9956A075A010FE762BEB633500431DEE78EFEBC527E53313B33,
     0x94264621A5960E0EE24C27926F16CAD2907F2636762E8D5A17E94AFD8E9D2BB0,
     0xF8972B6B918AEBBBAF4E889FC162C01B377BE96CF33796D4311FA2CB1DCD0122487ABD85A5884A74ADED8966283C7EF27DCA1D8263CDA52E4AAA24F4E9A5AB6B4EB84203D2919B0FF8071),
    (292,
     0x261923949E9661B55EDF6D2FCA4B15F91B92CC919C7F24E0AC1C2FC929010467,
     0xFED1845E2EAC4276729BE2440345537CB594D996F925CE68B88F3D8D50F06CDB,
     0x27DD79D91457B8A4ADCE5E7C9BC4BC12641A1B1F8BDAD5CD73B97BE7EC6D06561A6CB95D419E35C82BC635472790A82C53F8C6A14FE160840178AB5AEDA0CE2023D36E72B3628199F3CB519),
    (293,
     0x7CAA72B37A8AB3BD0BAC031A47606F8917D9F42C6EC2D2FB429FD9904A381F34,
     0x5B5853AB7EE5DE8D34E3D6BEB201094FFF8FBD1E0682F7F1EF87DDD65D7303C9,
     0xA6AAA7FA750AE9D6437CFF3B2EB8439BFD66A0734A85BE65B17F264401B28D4DE81C20C640F80D771491B41F208C2593CD375AA33AF685186DD073471CE468328E2F64ACBC73C83D7F7E54),
    (294,
     0xB1D6FF90F1776329C097793D9116CE71CC3CF4CE06A9402B2AE7F6CB96E73CE9,
     0x5EFF56FD798310255437818F7C84E9291263C4BE5674E80966487F32C7F7496A,
     0x408C4C67D7DD01326F9480C42392876082E2B6A5471F6A1161902E9510BEA6A3C7F94BB4F56EBC61DD1F6B7BDD917C0B646B84B2E324462D3D7DA7C4B8E964336F1C6D15432AF70A860839),
    (295,
     0x2EF29B9F0982797579C0295FC3F48DB7925D62C75532493DDE16B97E3993D81A,
     0x496C944DD9875BA60A537EF96BF4C714A0AFFF24387D95E89B42337A33110753,
     0x1A05CE93A9E14D00CFAABBCD49940706BEC993B7DFDCCDADD5A9DCE8DCE2F2626CED90031E4575795F9960499DFA594EA7DCB8B4436626FA4301715E8F0EBABA63745A16133B22F24228073),
    (296,
     0xF0D94B756288B707DAD8E169C06514F03D7CEB47EA8D3AE9EBE186694C574C92,
     0x9063FEC43CB5923DF1ABA14AF247F4D48820848D105AFF3D1E1AA014F0727E31,
     0xA68C9DAE53B5140B794028EC6BF399FFBCDB6B822EEF4743140ECAF2523AA26B56EADB23787AB4025FDA6D2E213C5CE83C2AC86A10A9436086C1B8E3D5BA657520BDE32D6A8E1E80668FC1),
    (298,
     0x6ABD4D9333BFAFBB6FA8AD52C3B042FAF49CFB56BD9452B315D53B8B91AFEB7C,
     0x11B05C2CA032ACABC3F92EFD155D5B2C4721058E67765BAD6BF17748D2672D0B,
     0x137AA6A2AC375219C61C5BAFAAACFE6942045EFA86CCCDE623B1BD738DFA8E58A95ACD552D8B7EDEBD2664EC3AAA7B40CDB6F9A566FD0873B5A07DDF255101CCBCF87AEADD173FE8AF2BBBF),
    (299,
     0xDD55C150A29CA526B6182E643B9EB544E651D236B71920E7B15A987016454B1D,
     0x44C757A542F4EA2EB39605D4268C2510AC685AABD77A8F5C4D95E23F4C2E9368,
     0x1F480F473443EC25BB324448D51B90AA915AF46BCFF1340BC694FF45163AF2F06399FF14F783E77CEE0D0A2286EC14423CEED6D91C3B7C58E5226F1811E7B5106D016F8854D5CC41A4DDA30),
    (300,
     0x85A7B790FC9D962493788317E4874A4AB07F1E9C78C773C47F2F6C96DF756F05,
     0xFA711B812C495F69AF25118C667CFE50B96477925962A7FEFC87E9355CFA0B13,
     0xA20522B2CB10504B7D553814032DA9BF0465DAAA5C7EB25B1BD4C58A932C434BB158B84EECE3C15B0351599217B3653C5DDBC35B83435E87D73941A2601183F0CCCFA06DEA313ECE45A9),
    (301,
     0x16886CF46ED42C7919147763063D3256C4D5D39387F0172325B9E4B898227F27,
     0x7421A2207EE73299D46192FC93CA03DEC824ED8DE2F48367EC5383170A17FFFB,
     0x169F3A1A3FEFCE194FD541E80481C30FB302AA7CD9BA13F68CEDE1BA1A27FB8C454185556DAFF59F4D1072669284B22F794FD9EAEE5182A54A1A0EF294D6596812CD08C15AA0F20E39A19A),
    (303,
     0x6FF180FCDAA3061808E8B306D6F0ACFF27968C22484FF45E56AEAA7B2B60732F,
     0x7D16D654F0C2AFF0FC254DAD063761A26C8D4022EA85B8CC22F3EA1EF69961A9,
     0x25525032F6E4CFE11082B77AA609D22FD952A881DCA0A9EFB444A03802FBA0FD6D3F0E01CA99467BA7A7B7FB5AFD1989D7A383D068FCA6A2837F4E59EB78471BC4E17B546AB9EF228C3FFA),
    (304,
     0xF9D8DF5E84D139B79741BBECA9AEEDC02CE7ECCF5EF163328BC63D79ECE7A90C,
     0x02DC383426073982EDA76EF8C85A7735F9E7D9F953F8135F1CAB284022ADE206,
     0x6213714A604ABD6E5FE70EB31B3DDB359988A55A28215F3641C8FF3F8D66A280CB15F7AACCA9F9F29B0950501F1D44F34BE04F4558A5EC17216A8AD60B4FC135CB41A9A74A291C12756C2D),
    (307,
     0x0B82CD70DC3DE9EAB38742D8F32DFB8D53E4150A835E54B63C7CCA20F253081D,
     0x0E8BCBFE1F7F6E75D32E20499329765F02EFFC56A922F26860D4BC0AADD0E24D,
     0x752B7DE98EEFC234D5F1D159DE4E6F330CDCA06F5C088B6F4943FAF3AECC5ABD4B56ED2F1F805343610F5BBCFE2AE06656B6136099B9BB2EDB208578FC3E207B1CBC1B1AF5F661725BFFDD),
    (312,
     0xE19B94787546D4862031E39C810F81A2D0172BE8CB2E3BFCC7AC53B7E81DFB49,
     0x267EB91EB5805268349A7CD0030247AAF1207378F0681DF267564FA9C4FCAF1B,
     0x19FDD9EA7BEE47DF6D3696E48E2BEE4F503A3460E4791132561399255652B765D0EBE6D98CB0A7DCB360D366AF8303E9EE0B83EFFE5B8121198069C7170A3A8FD62399BF733C0692CF3920A),
    (317,
     0x50A094F309C6F9560B020737B9EC722E4F75D1B7C41593E6F934A68A98450428,
     0xA286E222DFE10CFD9689EABA6A81F04489C86DB6869AA1B554A90F1E83778EEE,
     0xB8562670132D22FBA109F5E3E9FE1C2D73B8B21BA3890C5228DB6E4261E235504AEEA8D908FCE71ED812E93F82EAF0CEDF6035E4123DA160318E7EA0C20565F4E633A29CA6DBD5CFD2B6AE),
    (318,
     0xE290678CBF2A518F1F9294D456849C86D2FB805D77A00EC292F44930AE3CCDFE,
     0x1322378061C6F8ED4A84229A4492D18EDBDBFA4545D159C8C2F78EA32F672DCC,
     0x1E0120017612B7CB15163FC73A56CE4AFC4A978BDACDDE11F1398946674F895DF68929DB90BE15C2683D40DF17C506D900828CE7489616657B6ECF0AC7C9F065C24C04C8601C2602E06D30),
    (321,
     0x8B4544FC1FDFA06E456C1115A1DC831C85E7F1C5E620ECA51C20802D36A4BC6B,
     0xE3E77C41288F2602E722AF7F4B70E64DE4116FB9955B03B06EA8B19F7A20350D,
     0x685878DA4F286525FFD21A8EE84623222BB1D388DB72B6B56C41607D987C244D41A07EE5E72E92F6AC3B825C3EAE4C058A0F486382DDA0A79B969ADFE9D100622F07A2F2D4E50FDB46B918),
    (324,
     0x238E918AE286A80BE7D0950E536A1E25B98F917C524B4F8B8F3F350F48E6014F,
     0x2B0EB8522710028C12A9F02D8835B31C40D455079C90BF84F337C42891400283,
     0x1460991130630BFBED93AD2CAE97E8BB38D51615FBF711FF0908DE891CD1C73C2940A9546403CD768195173C00FEA6F4A7E55E27B9D2C99A81BDB86763CD1D5E80216DD4E31D49D9F845775),
    (328,
     0xF5EAF4DE39D745E72466597572A907BA5765395DF8ED19D1457051461540ED0B,
     0xA7018D958BA4757713E0B6652777C19E40FD4DA8EA60B9C5E514CCAB4EAD8875,
     0x105CBA069533F585CB718C80A0DD5C093A5E94AF6A06217D5A7A8C17BB00BE7EBF62C256032ACE0019E1AAF68B8954A71D51E77453E211108FDA04426D91CDC0475721F22DE894F07A8109),
    (332,
     0x0D2A035B8715BFDBAF586B9C402003E95DD189BEB02FDFD3C55303DC864F625A,
     0xB9C032D256CEB53F8B67A55B38B5BB6DAFA2968E6AD0383A07890B9732CF901E,
     0x1C6804067354DC91F005F9D34656F312923680CD682A43780369B32A7D96621F69E834401C52AEAC9B82A573EC11C5FD04D26174FD8412BA90E3150EBCB82920E0B6634118C44114C2C139C),
    (334,
     0x065210379A8F4D1A8D9B9103361874B36C39AA35A87E2CC1876745F9A3372A42,
     0x8903C32501079BD8E7FC8E69E3A735753C9F7D58D37497D474113E60A8A9C7BE,
     0x1D6B6B33B2D1FEFA0DF502A5BDC302ED6A2569A6CECFB637B66C98363F15F0B2DA7121FB3B0C9851554C3F0B4166BF344FDA8F1C03768108FEDDC056B5B68B93367CD89C6784B8A058DD5AF),
    (336,
     0x0429053001EEC810B1D22B59A2B999628CB29372E5799F7688236C81FDBC33B0,
     0x439C8761A2E77C7EECE6A6C1BB8D03EF363FE84F5F8571847E646DEAA92F7C31,
     0x5B4AD01BC2B066D6BEC01AC63DEB5BDF0FD645735DD64C43D064EE09C22236B1380D4BE71B11E305B1A097E240A37BE7F0F0C46920159ABA9D662D78A492AE8166D7C0FDFC4E9979803FF0),
    (342,
     0x06522B91F2E518E515462823821BB9CBA57451495C25E9C4AE26074EAB7C9C54,
     0xEB62F8D9FEC1E3DB0DFE79EEC1EC8547B9501BCB9DF23881C6FA1F07C4D6F1EB,
     0x14E00234C473C2F1D772E3AD73706522E87E11C0B2DDBE7B927E61409522EC0E23B391B0FEB72F70436EDA4FF0A3907902BA15467A4E1493AAB06534221192C8FD52EC34EC8BF0556A0CE39),
    (343,
     0x82A8C10F336A664963A104DDBF7F0F18BD4C461AEA569FFC82C3C7E4CB052D36,
     0x737CECA2C0EF72278B90501CCB71B6715E5C31D4CD0478C118FE128795F1DD0C,
     0x1227E51D759B8A4101C36AA555E6619FBC5323598D49A6602DC72750CD6904084046DD991CB8C6072FA3AA5335FBEB1D5860C767BF012697B21CB15FBE4EAF90A199C323F4E45E3752C74CC),
    (344,
     0xE5E2F23F7F3EBBD6BE1D440DE92F23F532C79F178CAFEF8C8C77C15DF280714A,
     0xA3452E9EFB6D41098E1016FF4C994E6BCC0C460AA877A9D46A50C9D52A7644C7,
     0x4F95AA15670648D329E36ECAA1035998103194646F826AE02DCC099FEFE4356EE3CA61C0631004F45F30D9083416D86236FD97AC24DDFE0BA7C736107DA6CAC242013029B9A98A1F66AC0C),
    (346,
     0x70D4ED5AA6BC59C5BB2E268F07C0BD6E13929C030AC2B7ECC98334D798D27E79,
     0x3E5AC9DAC3276F26893CDE54FE7D037FE75BFF36C144FC7339A367D7C90F9EC4,
     0x99033E7A3E6A01209E7149C1D7F1446BBC3DE85445DF6264C1995D9D96C0448236E45CDBA5539EECF38DC510C271808A82390F57BC1FE90719950ABA0E014794DDA7D66CCE51B1A5DBB461),
    (348,
     0x695A4BC690D371E49937DBF1EA9065942F4E021ADC54C87991FC66FC195742B6,
     0xF48BAD8C6797711C04460F86F8E316A9667BF88857910A17B9BA49275398F5BF,
     0x120D944523412871245F6B855010E050F813E3F8369569A277D0830F427DDBE4813222627C9025A1A85245FD652DD4436FA99DE40B5E2FBB0B1C138878851C082C7EC84C73C5400323B2161),
    (350,
     0x56276403F3A5F577CB7E7AAE006316D1346D804976604EA4ED181DFCB8155102,
     0xA14992CB839262596DC0720485EA3AC751752863CB1307FC052513A74C5CB298,
     0x31E0B8620DB6C818AF1A2AA1D27E599638498AB832D9AA696560CFCF5CD46E21A38BE280E63839C4F63CFC235A94775B4571DEEBE65955334D7F24A20EEDD013BA30655A1BF5F89E65303A),
    (352,
     0x9038876F21C3BC14111D5F6A04749D0734E40A537D398C680809355F764CF1BA,
     0x25FCFDE9A199E500ACC98A87B5B2CBB88F80EB5030F288E5AC1719774623D24A,
     0x1B492583625962365780F66CE431A7B2E53C71F10CF039679E5C1E5DC4DAFEA5CC6EC5243ACBA3DACA80617036D2E9598463571849473A8D480C4086AD676EB9CA06EEC0DEAE582AE1D604),
    (357,
     0x64778122214E38EFF8041796166104E732F5F664D38D77219B89045E2C3B0E6C,
     0x329CF0497E15EEC7B8EAFC4A0B8A7D1CD8B632038D4AEF81974CF9844611A32D,
     0x45FD57D12585864D0CACA54B14027A8B6E6816FC836CC78A1522CD251157DE6A6E067A02A87477EC6EE4FC3C53708C89EEC738B09AD818C8FFFEEAA6EB8B61466383FEC0B327DCC8D9811),
    (359,
     0xED4D826AFE5762F4795099099AEE86642B475A9D6DA1017C43D0CB9F1AF12323,
     0x8C6F81BE3FAFA5EEC8296F928AC7919DC4D88C9A59442274D0531B7BF7E48E78,
     0x91C5B86B99BCBC1BBA44D9828240A574086DEA25F1CD8C3BEDE1D2573BE64F74F3C37C87A5C6A2AAE88E608F6C7BEB482307072CC6E8A0CA6EC8B471D29B079FAC2CE32F888E4A83EFF5C1),
    (360,
     0x953365CF99092ECDB2F9A546E05CB0119CB012D173167742943296B9AEBB30D8,
     0x87AECB174E5018B2D7E5F7ECC00FFF007548DF4996FBA1C7132EDA351B0E6A8B,
     0x305E3A2C8B37757C6A2E0FFEE1E104CD1EF08B3FD97CA3C62B049F2ECE795215514CA3FD49AC7A698036E8AEC12A594A838A526B657C81CCD81891E0929C2BB42D5948DC2343721589F4A3D),
    (361,
     0x38B42924419AECC3ACD6F551346FD61A4D82AC2B55F7AFE97A06EB40CD109C4A,
     0x7F42C0962FEB2F73B2B0965A1F359A6ADE49D768A2CE6B07B5ACB92B73E05583,
     0x9055CE1C3D0BE88D024E99ADF181B92B64ECA5A77ECAB599B5DA5CFCCDD0BF36A61CA1FE9E78061DF3FFA253509F7345E4F4CC24B1160ACEF516434AFA1ECF93E385EE34EA0C1715E34B59),
    (362,
     0xD5FB3642DD34F7713EC01A72A2B48542662967E3B8FD89F6A675756D4C913FDC,
     0xADF1024980D25D7CE626A629EC2344AFB72392D1B4CAAB616380451A6BCF5A43,
     0x13F7A16D7E4EBAB8C65F6BF7F2096FAF5B90EC13A01D52FC6C6949356169EB301C3ED56DE281D2A98F4509A3B5511EF2EB2125A6B15786ABC898BA7F82963676DF62F87C28F712A41E1EEA9),
    (363,
     0xC3CAD4A8D8BB94A7B434CF70183E8615BB2A8F6224F216E3446AC2E982138911,
     0xF649BE278CAD976420742CE382DCE3A1420E372EF1B25B2759A8ED387282765E,
     0x36DCC347580C9A713DE3F5955244C6799626A563ACD4C0643CF08A4AF47FAA7DCB9B8E798FE09431C748AD84E50D0740C8AC2D6E535CFAB4768EC738C44FBFABAF2F57DBC1F6C30482F191),
    (364,
     0xA5B5088C01DF0902B8346DD2E5023D25A19CB524734664E100152F2AA8E736F1,
     0x12DC765BD76AE7E5D1A2707A8B81191C28643438320C1B9A6A479E04959B2BA9,
     0x10E1AA17FA4ED121D54DCF310648FA1814391E748418417EB47CF63F3F700A2C068D29C1BD3F8AF9E65D61E5E97DA35006A34CC1E483A9BA5B4E459882AE6B88A3A25AE229ABBC866F0B8D8),
    (365,
     0x2D408FF4D3D236FD54FAE40DCE3EA9ECD9212E5736591A9E55588E4A54BD6538,
     0xD596ADF0E8692A06BC6284BF0299BEF685E2A171585AA1324B9A05B50CE815B7,
     0x17637B94FDE44C5377439C383B7174B93649E200B1CD7F48FAD2A1211135B4D2675F387ABD198C08A59CEDDF521387DDDC7FE06C04ECAEC44F192131C6B69BDBFBD1052809A616C1B758014),
    (368,
     0x864E30EC83F1AB4985625011814927D897B2F0CE99495D2C38FE94479A207310,
     0x989969E2DA87A713A16AEAE70726860B9D2D97562560902CE87074EBA71766C9,
     0xD3528B75F2867BFF905EE0EEC536C20ECF561075787C0F72F280C558FB56812018B91DC9062CCF169E16415F82D757693CE6D171FA6099FF5A8D98B1137C3664D94392DC691F0634E12F7),
    (371,
     0xD3F332B8A0F115821CE3478CEFE18DE360120483EF531C277B30C46EB7FEC294,
     0xEA75B9B25D717861D1AF1C019C372941C8968B90EF134F9F323215E1BB0B2155,
     0xC32518E956E958F8A6261A9673479605C1ACCB2EC13267407FFE33F3E2299AF1E1440E3166B382588778B84FBDAC1B47C3DB4C9E7AFCF26892564125330B714B4A531689570E51DF23EDA),
    (374,
     0x368B590C7040EE625679E2A39C61AEBEF237FD4928DA8D6DC75991FD328618A3,
     0xE18414567D6D1E698203371F82B2D4359E3A48E85F75E6BDE58D69D900034BFF,
     0x818915770ECADC536C4CFFD7EE4A39744C571300363FC08EB74D16C97D111CBD2565D80A7B545FBCF4A16505BFE77C76878CFC220BCE3C8FA2BB86B71A6DE135E73767D1DB474DC78A8D46),
    (376,
     0xEF98E34F8FD7A186AB459017757F75324B7F34DB23EF10444A5B728BA70076C4,
     0xCEC5A252BEA1742196ED0253B89CAD901B68A16B8BAABD746BA1AD6779C75DB1,
     0x32371644DD3B61A1C6A8AD02F50BEEB8FDCEF479CEC50C2BE4320F64CCAA0E9132AA7DF222FE0F4CA7533BE9B42596D886FFA59AF2906AC856D2081A9148F49A366005BF0AE446741C6DB4),
    (378,
     0x4B5BFCE9275226A6F869CC90D81D9371592496FBC8B1510E89C56579B464B617,
     0xBA392B1C6B2D9FB768C8397AA72C1871127C843F6AAE70940DBDC3A7376AD092,
     0x1E96C92260D505122EA24CC04B14408AF1BCE76B6E25687E246267D1B1ABA97241D42C3ECB1E9CAACB8D6F66BD761C2493DAB6FF8179FC875C62DB76A2DDB3A65F1D8129CE27CD497EBFE6E),
    (387,
     0x5B66C2DFC1D2826618A872767E66C33DD90DD51414A3B87CA733383D1D895022,
     0x9BD0178E381895692217267B7407E98727FCAEDA12D8CF5449EB5472D554E0FF,
     0x20B6CFE76539ABEB2DEA02C2BD49095150161ECB8D16A31DE604A3AB2C49E74225FA6BAF0EDFB992ED28D54FD35D7A46C90A69722468D95392EA13D7E4E97C4669FF0D62825C2A4463FEFF9),
    (389,
     0xAEB5F70E98EC5E38DBD2D544BDBFF8AB99B583D9AF58C597AFAF868820381186,
     0x618BD6B0D25CA70DF08B76929336E421691B09730F2F5A052E7ADC173584427B,
     0x2C5713F6F7DA5424693176E039AA93217CF8B8B64A6A0C2874B2D1D4335257CF6A23B5B33F0C462F1EECD6486B70E72A73F8772EAE902D0795CDC38C791CBF9A6D4A944A9E14B7D8CB5BE27),
    (390,
     0x60F74920A550B0BED80D8CD566F2213F8EA83E7D8745B6BDC935D52C94388352,
     0x171A5EA81577EA382A8043E25CC46E7A749D05F7F3C6F94246F4CD5580765BB1,
     0x17291E8B6124AC6FAE38338268D30098039761AA27A4703500B18916D8E5D250BAACE0442B36AF972CD025B57CE3CDB5C8ABD351572F1739046F163C16124543185E3A58F979EA7FAB4AFFD),
    (391,
     0x0B289EFFE841943B84761E3C67A9C02A557679CA76AD753A707A98212505052E,
     0x07A981F0C21862A853B4F895DC62482C530ED7385E5D1E330CFB9D0FE879992C,
     0x178BE001A0DF233F50F29D8B119749A632475141C5D5E235C93874060BEB58755155E00DB6BB1B87CB1DBC33A90D6A1862B9C5A901E379009AC37CB009A96FC1D56DB5FD7883A86AF51CE37),
    (392,
     0x481AE134BA75525E901C75BF0AD6C84AE8F67752D830CA2649A9F8EE55640F0D,
     0x782742A71805F085066CDBDD55881D958DD4AB7EB4ECA3D5564EDA1FE8E5111D,
     0xA78D4701ADE6E0F92B24A53411C2F4DE407858F64FCB6B5BD4FF23C9327C86091E499D1D384A59AD982E559479A45A3552A5363B617DB0A68031ADD74F7F9C7D29D6E4DD55E138B9488D7),
    (395,
     0x4A9583A6485B5A5A81AC224A518EB29D1E0F658C8D91B0139419C80955FBACAA,
     0xD8003C9EE3C842F5EDE375A8A7768DB4803ECF119B7B37DECEA15631B4E8DBCA,
     0x125CE2C1B12E6A9EFD10E32A5644336F474666AA0CEC1FA44F2F36F4F24EF449391AFEC24FA8868050DD865D4652237DC53776045EA5FA78E76F3BAE0C4BD31A7DFBEF3B41563E70E493659),
    (400,
     0xCFD70505FAACD3CAF4419000BF4B6AB9E7DC2E4BCF43BBCAA550839CF4713B42,
     0xE42009E9905A10208727D0EEE735F95C0187D172A2928BB5C063DF8E33D7EBE2,
     0x1C0C46B7F293F256A63EBED234707061A35D053223C3979AA647FDA2C839058FEC0A468C549DF7CCB13525B553E8F404493ACD71A41D764CED4FB33373D11C24F9C87ACB0CA70FF3E9C0E6B),
    (401,
     0x44770A338BF0AAB83BB64E476EB6167A88156D168F13CE8626EE0912E59AD087,
     0x5B5930F12E9C40BCB3393A895C2D64576A3ABD23B7291B99C965C33DEF60A55C,
     0x37FCB96ECD602CD8C4A36F6B6DE7B18EA3E9B7C42AB40CD3BD322F625A718E6DB322AB08E3D6D98E369671CB48EC5DBE8B6A38B9EF82337048AD50BB9C93CF55F053B2A328348DD2923B68),
    (403,
     0xB15E7B322E404AEE319AC20323E366726503108D8EE8E1C83E32D924515E1679,
     0x5246A8190BBFB2915F82ED5650796F505CED5C2587347D57A873CEAF3D997E7A,
     0xD46353E6F83871C928C3CDFAB2AA656BEC4670792BCDB230E166EBA79C4C5C321DBED17493D5879E032A4359D90262AEB02F5901A361B3FCF7C2A879FD1FF3D874F4B92CC69D5F853EDDA7),
    (407,
     0xE8AAF3616A1BC60FD9BFC43C2C60580F479E9EC9C23A37A23CF8AFB31D918AF5,
     0x6CE693B64A37C6727E141041AB9A0D589AB9C303A5AC3D3EC89B6F279E79827C,
     0x1B6DCE21358404884EFB8F86E1CC302158191F483E2F02A71A17BAF71E02DEF1F505EF368589DE92B6EDF33340943D028AE0A3106CDFFADD939AB416CB9331DFFD978B7C751D7B24B744957),
    (411,
     0x6332731167BED8AF68A063EF22AA489CF6563620461AF26A5F1A07CB6B42F3A6,
     0xB8F7C3B220701320F20CA036761D3E56BF94A7009A919F1A3EA0CB81B74424A6,
     0x277EFCFCCD78B384E2CD373862104CC1B531C58BA6DC14D835E463BEC22F1A4858BA9FD951548C3E9390CEB13751BB1FADAC53EF04B586A7C1547C7EA88B9F85798619D301A4EE119CF74F8),
    (412,
     0x54A38D7F1CB06CFE4964B6EB4A72A35B88FA5898EB286E7985A52ACF8B8ED029,
     0x99C193B77DD723DC59B9DE738796437DAC3F7E3252E864D53ACA90FE34E4724D,
     0x259C4564798511BF60C46D9A23925429AEFDED9B2DFBA09003A511CE42D30DAE0F30C3C9749B7F6DB03B2A77DCD582E6FB28E42599C3D72A7CE9DD6CE48AAC17CF7F93785046136D6DFFFF),
    (414,
     0x954B544FC17CED5312093E635130275A5B39A16EFB1376D2D7B1A0297A9832A2,
     0x05386576DAD716159E0D21008006C849E8F4BCD445061AD54FEEE943170D78D7,
     0xC67DED08BFECF0AC1307963AE12DBFBCCF536B067DB351C94B43D911B7150C04A87ABFACCA77F9088811CE1EF5A37C653378520EC2B62BB9FEC8C226F1D36E6CE988CEAE367BA13A1E1EF0),
    (416,
     0x38ADD3D6209080C8EFB655513D9420AA457F06ACD3EC84E8DB84E208A0664BA9,
     0x526A576E39F0FE5EA03220D36DC86F1D2AA69CCBB27C5DE3201A0942B3D4C97C,
     0x2C1A3BFE14E425851085EB310F47BD7A4CA1CE1B0D7F5F2DAA737BD4F993A345A470F44BADE07B5D08DC705889B92639FB202D5279E3F7203DE53D5C1CF3E7962276406BD4844C16D9E69C0),
    (419,
     0x4BC4F845B6764692D0A9BFA81788809EFC5E2AA9DA5003BFB782BCF1D1CA4951,
     0x87092DCBB9C3D254E3B055FF3A76EC0564C4A7C57FB1783CEFDC40FC10B751F0,
     0x4914C3FF729B56142EE1D1BF974F9520669F3648752430BAF89F08205089DBEBF207F3984F81F204DE3F26BE34B266793905BDE0AC6FD184F7D496F059B99D20374C583EA94C37817F163C),
    (425,
     0x15356506F255F7E96CC8AA1B09DCE5728BD860DE7C6CC75F613E8A34366A23A9,
     0xCD15ABBCD744D4850D5E401F1F89A5DF122F37B4E362B4CEE3E53B1C00110BF3,
     0x294773438E8BC68A51B1A0A244751504BC1C1E009746D16ED627FF633F3175AB6A897DC9D3CF6BD8E3442DA012A66ED0B1DB1B2090DFD746B8B1587B8F33450D01651260463C119B48BC105),
    (429,
     0x7E3C8C6DFA04A536F7A26EF18B38764922320BEF584533736F728297335C0FD4,
     0x72EA16B532A7336D3332400B303C0236B6A1294D88CE7FE915571284D1F7C189,
     0x30D14BF312619811802AF30C4E6FDEB55B8EAFA9EE8C8BD6761382EB94893C29EE2092682547C21EBEEDBD0771CD98D51FA0EB4C5C0F121560042F12AFF645CFB11151D559BBE520E582819),
    (430,
     0x0D31C9CB3077DFFD921DAC67A08A99A99141A9E58F01A8212A7F83C6FE4DD676,
     0xBC6C2A27425073821D1CDFF595FFA3327E4FB2920FA946420B40DA036510BF15,
     0x1A7313481652917FF76010E9CC0DF72BD0785F63BA9C238A4EF9749B03EE03DC636536A65890D946F2CEC291C205A6E3AFAFDDC69865720F594B324B8E095698E55DDA9B4FBDFD33ED79147),
    (433,
     0x1E056E89B68CF35A22183C089089B90D5A147CAA780B1FD63AEB1350AFB0E5E8,
     0xB8241453ABC44C57DDAD6FF386D416F43E258A390C6F88379F80472B943F32B9,
     0x5C14D84985497E26C0AD142814A0B0788CC0C9A6F6115990A170D45D54117250D596053C9BA310321710DA03B58AA9A9C5C5BC734063FAF026FDFE08BC7845B5FECCA5C1924F84DC6E5D66),
    (434,
     0x32A2371E19493415AF2EAEE0D2C8108DE38747872EB0F194854DE34AC5146E2C,
     0x0D1716223AD8AAA0B9A6F2F56B25E17A34F8C1CF61C9551733DBDDAA4C159DA2,
     0x1575C4003B327C2DECB79A6FD04CDE8CB1172BE572BA7988B60C87A4670F30AF96383E64D7BCFAD672237EA57AF97B5429D19845BB594A283C4D149B638970398518B1A690315CBC674ADC8),
    (438,
     0x552CCD9A6DC6ED77BE4FF75FC7F23C78370628799F0042D5AC76A68D881CFF57,
     0x283435F57FB604CB60E16EFEC6616B21750CDD6E478B4D53C442706CB1162436,
     0xD20E3F13409455D8380CCB50CDAE8F05EF157A7AFE19416F92C924F9C40C8F0B2723694459BC292769740100B3FDD44B150DE299E4DF0B8326BD029AE92E4C7BCB2E79C0AFE3651546AA70),
    (439,
     0x43854CAF29DC2BD6C9F3E8FFA25BBA83F6B96121897044AE6876883ADE542B3A,
     0x563651760897632F8DDE31677A24F55834C5C9A55C1CBF36FD8B44803C9C6C81,
     0x30D98C6206F747C0B8BA54910A8F1D48EEA8D1742F6B658EFF6DB6F37EDD105294050F856283297689B496DC050FA9BD4435A91FBE9B5A5A04DD263D0E296CA4D090455A29AC49E1821E8A8),
    (440,
     0x4B4C722CDAFE6B53B6159CAA1834E391A7DBFE1CEB3C3046218467B781380011,
     0x62331450DFC53EFA5C272F61469F4B514628C2DEF16CA7C56D485C252AA7238E,
     0x1196900A0AF13D48EB1918A43748C0F646EA678EFD4446BBA89589905F346C0FB22199187C5CDE76661327F24969F4CB163C9A160495C426079BD87D56D50DB675876B73E88DC3F0615F4C6),
    (441,
     0x02ADFE17090E9F9C708C9B730D5FD084B6EFF990FB87796145C2ECF2D427B222,
     0xB5CE31605D6DD9C622CAE425CCD28912C4439820C06950CD4C86D9B453ABD7ED,
     0xA03E784A6E3E64DD9A9ED4A41323CFCBA7C7967AEF7020F7255CC90C762F96EFCC2946F636E2910C4F7CFF62B575A0CAC08693F1FD28CA0059B7BCD0939E5D8BE0537294BAE9EB2D7B9655),
    (442,
     0xA401466C36306589789149B4DEB5E01745007D49F44BE0106EF85D9F839E9307,
     0xFD8A17B404F35D096F88AE8E75EF3DEE2A4DD9882E57700936140ECA8398EC74,
     0x14354CF909C91FECEDB5A67F9367C8881A743DB157B91E0922B924BA8C5AAC15C8AE3289DE63460C4CEC3610C00128DE48B65BB3B1D0DC32B97AE518F81398559B3648CBC594A4BB267B737),
    (444,
     0x9E6D1D11B101055620CBF7A8BFDA75AC1FAC813A96608F9C59EAC485C16B9F1F,
     0x690CABF4E502BB7E742AE5605903CBCDA53EC8949C2E2D144C0AA2C1294C972F,
     0x16E06654637E5C9BB728EB1487881DE00511CBB7D0DCA076FAE6DDCD04E86A7D7B50C7BA06F55EA6D71A76EDD52E1FC4C5F1C12D5860D758C227A6952ACA0F8096DEFF56125EB470750A90B),
    (447,
     0x64DD7457E7D9D73908E2B9A0DC45272B384B04339ED8B2EDC907964611E9E9B2,
     0xEA90F8AAE214EE16ED608A72366998994E311DC7780EF885B29290C3823C470E,
     0xDC84AAFFDF246FE1463CD2A31E58AEE123846DEDCFDCA3B3E135FF51AAB98404DB2A0C11F4396E55D8A01CCCA3AD63E88F7DE9CF68EE52F194315E5F0CE087684A5C9E4E32B7042B11461B),
    (449,
     0x59227431BE607C6BD327FD714EB71C8720ABBA421C7F550A6B35767D6FA2176C,
     0xCB7571C4071C552765BD289EA3CF3F38796DA2B12C953D0B8705125C4861D598,
     0x2A7036A5F5B21E5433D1D21A651674204661C4F9A6E7A3DE84D727F01328885D577FB1D0068701BE775BBA09501396F0684144262C8289B1011A0EAE08514CB36AC58066E50B59D444E7AD),
    (450,
     0x8D58E0C7F81FFD9242435E45738A1FC0E1575FAC35347AAEA520DCFC7AFD0EE3,
     0x086FE370E64F07CEE9D9B4975A476A814798EC2CFB912159B8CFD28FCACD25DC,
     0x77F7A27928FF359D7EE96987A606FB8DD5B58B05F45E91A7EF81F1AEBB4F0747DD429F151F6D78A8357C1DD063246578EE123ED097811BF0D58FD531B14EDF5B85AA2764D58CA749456D33),
    (452,
     0xAEECA6C51962FF444E1B53EBA3FC648766182F26E1EF508878A3851D834B7BC5,
     0xF6CF592CC0BA69513704B9FBEC634584C850229916E8671A0B88F4CD1C5829E7,
     0x288EA662110F36D60CDF8DB6F2EAA393489129317C93E4F823955D34029C8260AB0BB687D685B1632BAC27AA6FEBAC996DFDE07698E3D4EB700FE36AE4195F1CD024C541D72682E52AF9D3),
    (453,
     0xE507DE9EC16B3BF3523A989C0F5FF6C10452EE909B66FFC16D7B519A57BB66AF,
     0xA2F2F02A8272DE6E3DC8B39508959AD251B6D3D004C8195259A501E28FF7892A,
     0x25C887995335EC3BAAAF4B41F9BE4068CAA796C3B1D9B32E13D222ADB53ECFD917ED5C67BC7A6DF198B9B7156A36519832966F8BD3DC96370BCF45278CD5D096E85582C51F71A199EFC418E),
    (454,
     0xAD67F8EC3B9270F37965744876CD683F96217BFBC3765457873DA3E3E7096167,
     0x13761DDDC6DF090DDA4EB8A942361149D13C1E64874D19AFDE22126B399A6B91,
     0x27FFFE5812614927E95A08009D463FB6978FBF68C09BA11516E320D8FEF356E29CFC3117D6D8D850B843A60AFF418AA3A795AAB76573BC38F2CA1B7B8928333BFDBF50835F41451BEF542A),
    (455,
     0x016F48C60EB84FB281903B8CB9F60B7A65601D76E2A579835569C98339B4A6F2,
     0x8613BB848398681D66F1E75D5B6EF44FD827B6290F4956A441D8F503DD32B289,
     0x1F18873C941B81FDBC2232B46940867114440625FCD99547E052199E05EAE13D0968E881C5F4E17A039DB3E466261E8842B08EA04A7BD5B9E257A061D2B00F1B135B2E0612CA96490CA8CCE),
    (459,
     0x15DEA416FA34584FCC90E19D69825FAE348D1BA1FD7AC821559AAC2ABC21DDA8,
     0x01FCABF21E19CE68EE12A3D284BD1304010FA5F5D45F9C15D4070243A8433047,
     0x3C467B91EDD5385F2637F78C3F1C3AE6443434CF22AF5D8C00A778CB0493E78144F21F6549484A049EE0D0EC5AE68F3808282B30033268838412FE830AE822F4BA5A87789033B6DB9629),
    (465,
     0x87BE732373BD4B738627FB63BD4D50BFD6F2BB81F804B52829549FE93FE1AC2E,
     0xF6A9186FF147B9B5FFC844B2EC0E255A1AE5537D75624288CE8421F87E94E1A4,
     0x2DF90138372F3F3E23E77519119AEA6CEB7B13328428D813E0B0DE07D6A1671105BCDB8E54C16BC6C27397BB406F5924948118BCC5E1530F423F923A7C84C1D68B60BBFD056DE4EC5512B),
    (467,
     0x43601D61C836387485E9514AB5C8924DD2CFD466AF34AC95002727E1659D60F7,
     0x8791C0007C09C94DB328034B88C5BBBC113335366679EB099A5E75B583BC2C2A,
     0x1A478FC4DE34C482FC765FF773FD7890E34F02CBDB4B3EA500090FA53CFC5F770189F3CDB1011F22ECBF0FB7CD187E0157FDBDF6771974E2C14D1965293B1823D24680E0CD31B6D84D6),
    (468,
     0x34FD3C50CE93565B2E6A29898E95F7F14FE4937014412B1EA549ACA42390EB9F,
     0x7F95ABE7E7418B02E0C7410B54C44E1888DFC8A3800FBD262BFC42F530482421,
     0x42D0A35A3C843CAF06983668634D2F22657BA383D9E0E7DA5FCD42CB27C8D76C11806AD9021A970ED01625419C25458C311A63A86A3056666E3B143E975EC80DBAB81D953E3DFF4D7207D17),
    (470,
     0xB1C145FA89DEB0CCE5212C847B322E73F0F9594FB445A474E885F0BE51D324BA,
     0x4D00ACDF2F314FAFFBF3DD2912D96F70337EE58EF1703CDED322962C0EC8D590,
     0x4C353F6BF2A05ACDD26E405EEB0F3AF55517BD2867135CC1A116F349274F4C159362C614E3326278FBE0DFDE8187C0516CAC4F6707115084E350321DE636E12AE658A2F356BBB4C1004B76),
    (471,
     0x175E7CB3CE4A3A437C7181E2C79FB15433AC1AA8E56492EB57627171F14DAD95,
     0x31CE61A87834F52EFCF8703F93696F425813015563CA5D9CE92D8FC281135B0D,
     0x29661A3F8D5606E897B3263ABB0846498435AD5DAF1FD63F061D9D60E0267C65B566BD65B4E7DD1FCAF0F73281DAB3380070DA7CCB9EA4BB7AF936AD92AB7C016414BF5BC9FAFB380585483),
    (474,
     0xE5D533D0B1A50075EAD13C9DC41A0CED9A7A2AA2B9C707EAB739FF14EECE9BE5,
     0xB04D308BC1C2BF540775F730082B044B038411DB97AA9E00145E649F093CD690,
     0x30BB6D2C0D6479AD71293F5CA0E1A0F100B5C74E86D8FAC06FC6649F58BEA4FF7F6264FF0C9D70A82BCB1B96CED3AAFFD04650DA6E833E3F12BFE3AEFBF2AD561264F746A070BBA937FA503),
    (476,
     0x8623A0242997D4D96B247DA76FB322B5FDD5AD5864F0B208480CEEC6B11708D6,
     0x78DF0C044A69B5349A2D3BD0CFA072C37FCB518A3801AE482E879C39E237AEFB,
     0xEECAE9100062A126D236196F4B6090E32E3C5ECFF513AD89614CEC72B4AA5628F48884C1DC755BAD281B54B881AC999EA2714F9ADEFA051C5F485C378B7CA6E1B27EF51851833A80E36A6D),
    (479,
     0x4DA26ECE9AD4600338BDF68B852A2CBE18225F2E2D6D5E626DB57235FB3A9D45,
     0xD10B5A637AB546BFCC610E2D1C3D61F461B0A806E7BA29C73D3DE909E9FAE659,
     0x266BCCB4577B4BCCB16E3D49D4434859E9E63BE3C6F17D43901A92067BD172A0ED3B7A7F33DE58BBAD7BF3EB1CB823BEB39F763D6C4C344D04EB2AC4AFAFAF7E95AC3ECD44FC3EC65A7CA0),
    (480,
     0x05C4F5B92ACB30EE8C7EC4B0EC577F41A9502AF9A5A384DD3386F2303E62A830,
     0xF7515A08EBA21C5C98637931F8D174C90C29537E44E2DFBC628E63CC35D070FF,
     0x33272C5791B06DF0DC0DB1F151D7ED458C253C36D999B93E541DCDC626F7EC4AA15BE38AD792FF4B01581A5557219B522252D8044F1623A2049ACD5E0DCA095AAAA042EA86A85137C4C0BD4),
    (487,
     0x5D9B6C1884B79498C6244FBF262922C6DC1CDDB73CF70AE01B5287B05B5C6350,
     0x328E831D2F2B162C4ABE1644BB54CC8518DB178C5B6AE97E5E85110C7D7FDF1D,
     0x2C263E6C87922BC999E967225698B21E3360446075F52EE65107D73F9230CB873B158FAAEDF8A6F39E4E3410E9FB7D1F151E4D820B71462382BC6DBA2F35AACAA463DB532C1D1D8F518413),
    (489,
     0xD1D1360F37ED6E69D4F214C6323A53B7E57D759555904016654C49F04E02E21C,
     0x627EEA93C6C9B53F9455941440A8B1006EBA68D46C922B6A1521F3946DD15E4E,
     0x1E36BB626D603867AF9BDE8689A82C7FB489E69EFC81902C0338F9CC03A3A6656222DBE7CD67F3724F0D01A504F9D593139187669D7CE92A1B7208F158704145E7D02FB23AAC045FCD6295C),
    (493,
     0xF3026B97163DF3BD61B88B7873864480968D1D7B83EF6B0131090FAA18284FF0,
     0x177C3A61682363ABBF281615D59F06FF5F87644C84D670E9A6C56AC1B611509B,
     0x18B2F335E5C2573B68DFB41689C772E0D7BF9F50FD55D460F9414C199CE8D7646B806351404D7B9063C8FF27F3A6C1AC81980CB9ECC850F4E6322FC3A356C8EA12185080F5C12F637B8C585),
    (497,
     0xCBF9BA1794A95247C39DA06584308CC8E0EE591D31A9B0BBDAC67280468447F4,
     0x549B18C310FEAEA10225FADE934112D34058101D74F005381B82796AD0461736,
     0x19DBCAABCA3D3418F84F8074C18663184DBFF70090B2EB8E547399BD3EFC6CBEB53E4123119C98FF7F2F35DD061DBE850BCC3DD75205E893C4C88D6D0D5BF6123A91E1475EAA791B6432F38),
    (498,
     0xE8B6D43B8C8AD16BB46EDC0609A49FC044258F8BDF27A5027958202262098D15,
     0x7A7915802F680F1BE87A2401B585362556C2EBF4E697B21838C42CF00C2BF1AE,
     0x480E6AE4C067D546B8BFA9BDCE0C454A27B7C7AAA1A07B5EE88B5B435DBE8717D153EA3F736B61445A600EFA87837D30C2767268BBF6824534C1A4E7CBFEC4ED55C6D2C79C5E7EA701EFBFF),
    (501,
     0x815B2AE46FDCB55D926CDCE82B4F25D0391323123BC180FF33FCF13207EECA64,
     0x62F637C67D8863748F1E2E26865118B999285B8755F25512C968B4FE49B8C971,
     0x1481FC23373BEB8A0A3E78C9D9B2B1D1A5AC1F5EE391DCEA89FF8A71355AE163EFB599ED97642CD084F28640633D1AAC80C0FADB2034ADDDFD77F1618DB1B6B1C125C0A7498190AEBB1D9CE),
    (502,
     0x7DE7FF4ADAC9E8C041261D431ED5D6B5C402465AC9EF1ABF1027F5D7ABF26691,
     0x0F48823AC5970D4E125DB2D93D7A3C59212CC034812A9C4033168355C890AFD0,
     0x38AA254E220C9345D084194707F8B4DCEEE3A15E2B9972087504E1A6D1C3721AB0A729B46F5DB5D447EEFB917B2A6E97D7CF792EDE20A4EB7FF9B720D06DB0C263BD8321C88AA3AFB91A41),
    (506,
     0x5578C43AD6E125C449C76EABCA8F836F15827AB192BADAB5A23DB209B94D95DD,
     0x9BAD7426D55014A6DA3D9A9E27442208F92BECD5521C791DFB57D6B50D57BC3A,
     0x2BAD7660BD82A1382BA8DF4FF36AB3708BD62905C14B1F241EB4A9006D9A280B903F48E8D21CBD47FEC2AB7C3325B6986C53FC8961B4B4392B8A9D46C310DB736388C755B0CBD7828ECA3C9),
    (512,
     0x465370B287A79FF3905A857A9CF918D50ADBC968D9E159D0926E2C00EF34A24D,
     0x35E531B38368C082A4AF8BDAFDEEC2C1588E09B215D37A10A2F8FB20B33887F4,
     0x11D43533DE7533995C6CD55A6F31241143D208F137EFE017CD5FFE8D4EAD8DEFC8ECB70A7E838FAEE824F1530CFCDBA20AA568F8B49988FAC2C24BF014406B9BA757CFB90013D86BCF3E8E9),
    (514,
     0xA7A4C30291AC1DB24B4AB00C442AA832F7794B5A0959BEC6E8D7FEE802289DCD,
     0xD580B4242CF68189AC1309E79C5A2132D2CBF0E18BE6D0B37D05A32256CA0C8B,
     0x1F0F6238E3BA317DB99BAABA58045CF34CEE401670A9F54DE417918D1F136DA96667029927AF4D4E89248F19BBA5DEC6CD4466F752F88B665BAA73E5B657882EFB58964E3734C9EBB86CAF7),
    (515,
     0x83905926C03905C3A9644A6CDA810DD292602A5050C52A219134FC4DE3599E9F,
     0x4293260FE8AF6792A20B115EAA8376389094298B21D9DE16CF20E0C57A46089A,
     0x3B97D1C0541E41F6852905FBA65C1AF36CADA6946BFE532735CD909D752974948FA4647EC668E5F7F64C7A005D5BCE2DA807E5B4697AF04E942412B3B1D41584B496B6D57705D2B8802483A),
    (516,
     0xC9FC2D0F60FA396B2FCE2BCD008357996B91A329BCF43772BDFE3AB948C18713,
     0x1F59F09EF0F5BC5EC247BBEFEABC8B34C2254A49EB779F5EE0A018983033D4DD,
     0xF8B356815B4723D75F1844E8C119040BF8B7A156690D77D573F1BEBE516550D91A18EBFD27D7ABF3CBF635CE8D7B9657B6A0351C16182B070EDEFF820A89B40E221A6D3A4929C782481C95),
    (520,
     0x1A2DE933EE5F397742910FA6B0710FA4F6C71FDC489C2AABCD8DCB906A97A9E4,
     0xB058CBAD6D52D411D3EC5F0BE3D23389F56044D7F4772D4943817A5A277BAFC2,
     0x13F765352CDADED348BAC62D1EF305B211869073C94C6D8268B9801A9BBB0D1C0345C2B18F5C41FF9F6DE612A9860AA38637E66A827A6AAD01AA95F0B20FC6B561AD3FB89A91A19E83B5223),
    (524,
     0x83F5FD160D7F0F23280A47018A86709C3079A3BABFC70849C00DD111692410B9,
     0xF410A05DE43EDA3087A7AB4883097C0C4D47E356829CBF59FEA36ADF341C5AAE,
     0x35C3699FE3178297677A5D4FC72BEFC82BDCBE49346B97C64FFF4F26A2B0A8EF6680EBB7DD30BE32F8C5F6C7CFF69CEF0F3DFEAC7A62C0E3C34A976200DF5B284E81BD0F1A282EFF772ACDC),
    (528,
     0xA16A9727177CE6A8FC917A8EED1EF998E011AEC408030876A4FD557C08D96642,
     0xFEE7D507B9E18CE3A6AA0502335FD20F2CAB90B6844EE52A20BD2C6CEEBA8160,
     0x109817DC9C13796410E4268661CADA9F4E3377DFC6EE298D3635EBB6B1C4E9A9262C7DAAB6AD48DA89DF18FD4434417AF262FFD5D32CB4104C38C53A87E6D66DA4BBFB2779BB95CDE25838B),
    (529,
     0x4725B3E9A3D00DE48A53177C9FFF831F733EC89BC2994AB23FE815F109B32729,
     0xAC3B7747DE38C00F145FDB741482BB52324127CD2979EE12D4A9E689B9F8E778,
     0x53AEDE81A84B52AED154337DD54EFF4A6FA24726E0B4A6CDEAD4A72C3BDB15B56B8894DEFE842A2AE84BB09493E34CCC680864DB9FDBEEC7357DDCBDAA04254F50FEB35EC6B7E4853AB4D2),
    (532,
     0x9C4A908D3E6527BD63C558FF35816A45304FF65895F524AF38FB9AEF81ABF9EE,
     0x75A5DF77D74E01A8B7168F9D46265F1EB361D791B1C794439B7CACB0E8DA5EE9,
     0xE18529357E27B966D47157E5BDD3E14F30346C53B84FBF3F88FCD4492D2D1AE4886D931BDD6463A46B5E80FD1B21C4E7FC5DB633EBD300C9A458A91E988A21CAAA57838A04861D50433CB),
    (535,
     0x06DB26B37D4FDC5913A1A01A14C92356EE44E2C97F9D72CA7789DE338EE904A4,
     0x14FE2225BF2BA0CC28C1C409E9849C4AD8ADF79263869B6854A28AE9631941FB,
     0x7C4129A07660DE992BC88B7DEC6189161F45F78BBA7CC6CF5D19504E8D3D5EDF2743332FA11F6272FA901523D556236FD7E8E48C71B039567E29119E25D6E6206D47AA9EE3FC69415ED34E),
    (542,
     0xCD7942D9D8C4197E39ED2BF3CC682DCB2450DE4587B0DEA101F206B9019FDF0F,
     0x81A08E16FA78A8C37D021D66C139662578E0C74D17DA6C0D0E2C215EAA4EED32,
     0x13A49AF66DB5FB5DCB6D03DC860115EC2E38CB4CFBDCB67085E68B60B86E6D1CDD6E9026E72582F20863DEDB573A23F189F80D7F6E6194DD4B7369807462E7FBE05B209992EE7B477785437),
    (545,
     0xB57247818694487E7CC188B336D116B054016A99207319200BA7BD2996583EDB,
     0x5CBBD1861F80A4BD3D58262DEBC58FFD1D278FB3B4D7FEC6208F628677845CDC,
     0x855B16C9FAF21D646515E7980FAD519358694A48C9C2DFE4BAEAB7444EBC029A32DCC0775315A23B36448CA99F81D108C2C8EA122C1242AEC70C8C399308A3DA5933298BB3B85728D3892B),
    (546,
     0x5A95A9CE5AA070EE8AE158988A0B9E34E98E6371F05F4318F88C1B7E2C812387,
     0x7C95583B1F530858B7B580A9D906A38A8BFFBC3C095FC9EF5EB7B339A112DA67,
     0x4FB097AC7ECBEDF5307E72B32C85D6788DC7DF59C9A01EF2686655C35FF70E1AAB416EAB0A0EC6AD015382B74C64079DE301710DC8E7A2D33A3870B00587C133E9F6448AB53F05FFF1D5CF),
    (555,
     0xD811D8C4323B43702607C25ADE936C0AC2E4A44B2BA51F8320C5179E745A7E29,
     0x6FF970A217BF47F80DA0AEABCB490E3B46C6DF3F69F9E93C3C4DD94AE7C05345,
     0x19D171D097DEA353F821A506B08067CF4E7E8225DE5DE70DF2844BD50DA087EE0423D5AE5034C46065ED591C0A03C434883F22C4CB26DF4989888B42A815B5B536FF2EF6A8F9B4296A01DCB),
    (557,
     0x101EB5D3B5E5AAFFE39BBAFDF13B5FFA33DB68AE1FB09B0B1CAE25E616C43EEE,
     0x9D6A55149867725A607A1C96EB03120CA497093934E0CF4A1631A63ABAC5DDB3,
     0x1B65930C34DFB7BF7E06CA6862864B8FE5DB6952FB1645F60C368E94F0AB6CAA6C5BA75DD5055DDEA01DD50BAAE3FD81FE0F1C53A664D0F1BDECAC10E3A0F13B39CCB69306C8E0ECE204A6A),
    (561,
     0x53D633F3F48EA44D273D8F1E455019A949D95EEB68DE70CDBD1E964D9AD0DC16,
     0x1B26ED76964DCF1B3F7FE6F32E6DB7E68E8FF4EE48FE63AF48FFD33BCD1645FE,
     0x826DE38031156D2C8B3AE638CEEE392D8B8D746D2DDD8EA29D4AA2AAC516D52AB0B8D0291443458DE046C5A911C64746A8F90D542F7196C3F4BC98C8438DD03295D94CC66ED1D607E0D6FC),
    (564,
     0x036213D1501ED4DC0C7BDCDC6A9F1D60C6CB558DAFAE1EACE5ED2ABA3B2EEF5F,
     0x6FBC1719C8D7E4AA3D03DB1FE270AF92A6641D025DB5BE01738642E8862561CF,
     0x15751F335EA70D37486752D6B71DB76F1F3DA0B02E840AA010FD7F8F13F1D9B288DF87BD2276F82EC13190856DEBB036DDA407C5F686DD4F16F2A04B26C6370C3486DFA05886CA05B64F87),
    (568,
     0x2D0E3832C551E12548E4C32B83C8EB38EDE41D09C0A9A99F1A0B469CF2A061A3,
     0xB06A3DA98D1C804402D1D3503E7F57758E6108BE329305DE9A22F211B2689848,
     0x1056CE8F143F10B7B6079857128790A4E0C533E53E4F29132BDF6751CBF02AD05071FE27CB5F4622DA9C13EB2D13BF82C9E23D1DC13E7DA718EAB3BA4627ED1E4A5E6A04FED0906A17B29A0),
    (575,
     0xD2971091200881021154F4D3BA6F2DA122FA74C64FAAE05AD76DB7B09AD61FE5,
     0x7350EBAAF2CCF3C8F940CC14151C23C2BC33CB736552815692648F6B628E3FC8,
     0xC7AF416EA397FF349C9F20FA70F6710F3573B2925496BA9E3763D0698260DEC706C47CDAFCB586642957DA5A3AFEC5482DD41A0035D8B9078D70CAF3CAD979C00C74117496C666F1C527C6),
    (582,
     0x8D717650066AB431FE41246F0F47F7877B58AB757D75F93F3E3173D6409400F3,
     0x9B5C31D0380602383BBD1148DA166798F875D2F184430D41883DDE085C15F2C6,
     0x1AE5A540E982B30420DCEF2869E4C667A28EE7982617F5B8C7950B1ECC62B7D4422CDBEB62A81AB94299EDE92A106A7E4064810CF7BD30850F3391D049DEB1C16D4C4F7F9157DE8CBFC5BC),
    (583,
     0xFBAFE7FD7836B42751CF897C5D42897C7650ADE8EE1ED01FE0D7DD2CAAC549C5,
     0x2F51194352D07E517B7841F58EDA5225229A7E289A453AEB5E70110E12668436,
     0x18F97DDA2189C58822B032AF166CE54B00CC2608547C855681B553BE4B18AB75E1D353F861D527EA110EEABD1579745D64E6C1727FA99C4015D64156DFD35B23EA2B5346534C545EABAB1CD),
    (588,
     0x637B5129B8934702E8B5FA30692F120A2339A7C337456E4844E0EA5436C3A2B7,
     0x4B1912812A80F18D2602DB161BD08DE8D0708E8A81D0656D445F0B6CB5073F40,
     0x6B7097BBF5211358C0DB1A276157821A791DC37982B31AE96233DFCE38FE63128322F4B58A0042395DF61EE02764939C0447545A5A80687706A267D9383A9C9174D1AADA0F6285E34BDF0E),
    (589,
     0xD125CC3A8073156E0A166AF8FF940A64713D8F37B86919FB157CC380224F458F,
     0xA030E8B6AC4E37A7DF01054AEA23A78E1BB7A22EF26052A3A034ECBCBC35ABDE,
     0x1D2E3ADF065B766A374719F64E83FDADC5B7F467EFA82EFC3EAD59FE164F48B6E356210F01E1B832E2FF8919396583235DF308015CC4EC4A08B4605622F935A9D1698295FE6556492D37AC4),
    (590,
     0xCAF1A859F50955CBC1F77FA1DA212F98CBF347CBAFA755C730ED548502D8A344,
     0x4284F31EF7AE5D28309180A1516EDABDBDC841D4E85E39793A9F13107BB34412,
     0xE7B6278C7BD92D5C624307A41E8CA3AA1FB67A05DABC6F54CB009AC26AC7D9C9ED74008730E5B1719AF2CF946886C2347B6986956B6385430582511BA840AE66FADB9986BF66B67DF10ADA),
    (592,
     0x1CF78F169E078B36747D0E12B8C703B43EFDE938362A0DB2B7AFA554A2E987AB,
     0x6CCC9151D039EF117E374C5FB904ECB7A006590B5E1C3876E4DC349615467306,
     0x34A428F612E388D25CC2A88C257917C788734F7CE80C208B747C951FAD1DCBE96C10F06B7B34881A8EDF2C1D0F571D211B946FFA6D5CDBC505E0B7A673C0A084E5D8503124C2AF3902E62),
    (594,
     0xB749A81946D021F6322EDADAD09A1967502F0D2F3BD7643300F572529380C217,
     0xADD760DB5EB1E521FCD869AE452E2231915F37FCDCF424DD64F905EEEB8E95FB,
     0x876F6FF414FE0ECFBA325610675B4A2E8CC742FA69FB3EAA2A08A71E25013708DBD58507F874FEA185F3867E9CA2390D5F0230C9C8F1972101BC56C4FACABEF1B70DB28C116030019E56),
    (595,
     0x079E64C7F45F91896C92073E71B76FB1E5EC912F0DE11BA7D7439F4A297807BA,
     0x57D93436B354963C5891ABE3825D89B4D17685BCC9632E7EFE85DED75823C921,
     0x7308389DDBF4B0A29F0731A883DA6FD857557FEDA9FCF045CBCC9566EF4D3E05068FF368C6DBFA0AA118560FD5C46FF019BFF3BCB67EDA657D5095E5BD988E7998A5FD1BCF4F5511DDFF0B),
    (601,
     0x1D1A3D010DCBF799D551621C54F74720EAA2311C3FD9B1D0F4F2CAEE4C3196C8,
     0xD5A7A1159900F90C879B1A3013945D8C5453BF1C07E5E33D6F8FAEAE439734EB,
     0x15CA019549C547396A93F552A02A7E06C10B38AC5289A4CAA82D2E8D8D5B694AF28B35A56EF4D8DBD9AC5C0910C4043B8B29CD3AC96113A2C446F60291AEE96EAA8687D69CC0D5DC15A4C19),
    (602,
     0x171C9BDC20E8C506D4174DB9D2BE4A55F0A4BD10F675757AF3406B73F21727E5,
     0x82FA9B7C03ACE12E5C1829D9A3C80B99ED9C46B7D5CAA8E383CAA79DEE3B1343,
     0x16BF34DA0DABAAA9ECA730F00CAF00F275D9E028D1C981E20FC411EDD0AD56286B9BC72DC5E953CBA3ED52519754B5A5D3FF0A5EA3D525EE9D54AEF533B5767027B9566534E29359CB7A230),
    (603,
     0x574886808FA99EDE00CA97D18582A15162E26D5C7753A5614F4BB1DC28E76735,
     0xDEBDA8597117EDE0DCC0ECC54EC1A494B3BBEE3495DB2B1EEBAA1DB92FC17C6F,
     0x389F4D609DA5F1C9F7026F8595C997D85F77299985A367F204B10C0B4C207184DC34791368F3A0A1F1F839116FA738181A28D6830270883413E2325510E189172F9FB46F548D82AA72FD0),
    (604,
     0xE2A15C78491894C48B636C34203A4DECC252F8425D5A6AFA23F8BAA01D4D8B3D,
     0xCCE96AD1D66653849BAB7792ADC91A6F10C4BF9DCE317501738E1B298D6C0DD6,
     0x204753816208729F4C6FE47C21A40443CAB53EFB5A90052C7217D43E735433050C0A3970D130E23C3F48613368711A28A1A90FF25D6A00AFCBD56001FF27FFAD4DD54961217954E27D43786),
    (606,
     0xB72037B35AFB42BC95C34D822C50515310B9393D6E3337DAB0E273CE7A0F754A,
     0x0B615EE217F859B3DF53402EC76CD494834301A1CED0129E1E7F0C7CBEE69C9D,
     0x13C6E5F5A069E4693EA0F556E90295F6C0D43458081E8D297CF701263ED7965FA21962BA547BD3D72766B522A74FE240BB8C099E6D16476A1B91C5BB9D8173C8DA01FA0B28E30E44F632E7),
    (613,
     0x33A7D639423E1B366A93AD99EAB6444CBD0C251F6CD8B79AE0344EEF6FDCFFBC,
     0xC26112CC006DCA2AFA52684FC9ED22D32F067891D5BAC2C02BB86E3B9411C61E,
     0x40D798FBE74A33B04A5749983EDE5F28223010455C1014550F27B26C7A7ACD17A7932CE580E4ACE9F1086C6AF919EB189C3BC527D1BB2BF9570FFCE587345CECBED93F6F29CFCF96476188),
    (614,
     0xD99C891AC454DEBC137E26D4204FDC5B820FC2B34EA76812069C527FFA04490D,
     0x23BF7F7EDB50C31A7BD099B6E30ADA67FE5901F270869900A44259E5962E05A8,
     0x18C60629AC839BDDD795C8AE3280E6C524CD6FBFEFC4468D26D1ED3C3A2C6720ECFD656BC838C86E9416B29CE2ACA4B51E377B5A49B7894D8A7DEE3AB78CBE845F37576F5FCAFF9EE015DF),
    (616,
     0x667E5FC17C0BAF364F7C82486F16D7C059E21EA96324EDD7D2EEA6B3ED7866A4,
     0xA8AB955948F2DBF7F59B11B8DD53B93A774AD81B2A754CE76A986811211A5ED1,
     0x1BEAB8696B76EC6499F0C2F1B6019B50A82CBBB50ABABE06B752C7A40CBE099D0BED5ABA869E774C5770E2557B70D14F5C1159BA9F23DC6B0355BE6702064158B1B2ABFF1F38016806B5C99),
    (620,
     0x840E7448C0775357C20E0AFA21F3A21ACA2E1211E269B105200DFAF7D2307FC4,
     0x6D2A74ACD93BFE978BCE601A14DA6BB163F6C5D3B329D8DEADD344FEB475E1B4,
     0x2B1DD6861700B281B79250095120575FBED63CE54A1B174F253EFC3F7697BA3E38704945CB1054A2D7A87807F8FBE1B984406F7BFD30002EF3543F1E720FE5FB2FC757443555285F8F15BB),
    (622,
     0xF033C6B1DA6B2901C2B9015076C6DB569E441BDA445057561C5EAC7DBA3007A7,
     0x19F75C627CC0F52A741F8EC93EE0A38CA1338A69CF7EEC1B29D667E9DE390B0E,
     0x9102B0E6BD4480154A5FBF69F690CC33EC69966785B6FD436D36872BE275155FED929CED2D6E26C596310AD7DA2261AA11ED442EDCE121FC1AD1ABCC9B11575E0252C0EF283C5C619F03BE),
    (628,
     0x9DA9AC3361F5836E520F3EAEEAAB78FC42CC9703C37933CF86B7458C2087F901,
     0x12F569A3B18F91B70C0363952D5E2A01B57E154A6AE1A644C20D68B61D5B45AD,
     0x5A765A46993546B118550D45D3E96E7567D4F451A06E71F61D274B6C5B340726AAEC8CC6B0585DF23C4B646865BDC4C33F25461DDCAC37358FD68EED9EA262A490150590BE72F43AB44D62),
    (630,
     0xF08B854640041FBFBFA8507D7A4E3C2E1555FEEF433D2A8E695428A282C3F9D6,
     0x4C758E67346D77967A41DF5A8F4501E2B1805C06B6FA1F1F04B16277BB9B7796,
     0x1F14DB1648F3222C20403DB9891085EA75D40150207ED6188FBED2653DD93653470F97A241822207BF3807DB0941C0BE31BF4F9B43D582A503199D845563287B24BB5C2A560B8D32CC35196),
    (638,
     0xAD3E3F036C47BB6F75FD4D6FB23A503F0F567785A515979A0A788CAA64B7310F,
     0x4AFBBED54496E26F7C69F63AEB9830CD8676D861708D3D9F7BF6976781C5E5B8,
     0x858059FB88DB58C7F6F630CAFCB9B5506D3114A8785335A82F07E414FDED30CB3060730FBD235A4A5D33722699FBEF5C1FA919B0F9B3B5BF058B60B956F1D1CFAA2D295D6AC81A2E3500DC),
    (641,
     0xC010A9AC83E0742A0D3348DC3DCFDDD234170AA228D36856D8581B1A0EAB38D2,
     0x634C97ED0644A68FE1F1DA1F190CF9202B2DC810446B78EA9CD276843C76AAFD,
     0x5B5D1F4F4EB7059CAE08A3CFD1853823EFB9D4043A0C267763C42685807B1607BB07080E0A2B8CF62B4510F46D4E23D7310F08D0E78369C4328AD0CDBE716B05BF80EF98D141E9D7DC1658),
    (645,
     0xDC02C852EFC115F1C5C08540DECEFFE5D68B82E599B787115A7A333DE8DDA172,
     0xE4E6593A8E1AE842CA7F4EAED8CCCAA28A35F8DCCB8549BA2367FAF55F6C29C6,
     0x1CB48A858D83432B2F5C06065B0DE611FEB0917747BBEA80FAA122CC59DC8204527AC7F7ACF6A6EEE0DEE33AECF20FA449F24C733B5155C67EBEAB6E4A371D4024A065E82C11F8153C45B14),
    (648,
     0x4A05F2A5097AC6DD9784A2AE0A2F03CECBB44B1209C7492FEF11F3D3B00855B1,
     0xA2096E1C1A1F147EADE74B7D5F04551589C797DB963DDB1AD7EC1B278357F945,
     0x5302A6422293628442660B1958108C429EA993FAF47227BA5F6FD82868C1D2CB35B5B4D752C5E52C644BFDA456E9A63809EC6208F1B2AFD2226430EA76B381C515EE1CFF6D050925F2D0DF),
    (650,
     0x0A1FF4BADE71342DBE04281D8540C7976A61B83BD2750888C09702E2B4CD4225,
     0xC184228061923AB17AC986E96938E54D399CEDE7C50DD44CB40528961982D6B9,
     0x81DE4E58B2028628FE72BE48451DD923222C8D7620A9B3ADB52B4E950C0F92CDDF4A325DECDEE2695C1613968178D58B3117C37AF8E71937F7939CEC012AD4DC8F57F34A5F98ADA490B737),
    (651,
     0x7CFB203D07BF5669129F0A3E325C3FD6B1B9C8044932F0F3794B93571E7313B7,
     0x4F76B9FD24339C38C88C4217387B016DE4AE08FE67182D3982A45BB4E82BC60F,
     0x44B6807442FDB43261B92CC57343DD12C29F99AF9A47AB0BF8766B3372991007DED401A1CABD1DFEF02E1983969EDC5A032389C22F167BD0E3AAD02F0A237226D5F6E20000217B6FA25CB2),
    (654,
     0x52478F27D3BE82EB229D5D61118955CED412E621C710CAEF79E86422D0FA5C6C,
     0xFC7785CB84D0113CB25968F840CC256FEA7A6E8967F5E462505DAA325C06029E,
     0x6D05B5DFE6C4A897682FA6A6F131B35BE74474E6212B82BAE1BE9FC7E30DD9483A572E8E13B3781B2F78381155E85B1D638D0B7EE1B860363075051E4CB0336234772E9D75CE2F661A9197),
    (655,
     0x9FB6414881CD5C2782DA071C01F98D71D9815FD22389D212C66ACE660AB0D9C8,
     0x04C254541A5137425F75E515C04F1C73D11D50479C76B09BCE23C13ED1813251,
     0x131DB0EDB01ED71E98C9213393F11EC1107E79715BEE82FA6CFD727AD0EC26903D759906C1049AB7D8E02D54352BDB2B8F88CB547C6E6C161E5F17E1C46C71A7C3C4DA2A40D7EB96917081F),
    (658,
     0xAF79F2B0A10190E76F22A7C81D4BFD46256EF7089A9AAD99908201515F201C57,
     0x398757DCBE05051B8D036308A111327F39F60331AD6345C3A5EAC4903B4AD55A,
     0x2EF0141D952D702D2EB0B25108D9DE0B39EBAF757D881B027DE0CCF15A7784AF5912478ABC82BFAAB9A603B758F266DE0ECBFEA9DF9D869B821E253AE3DA4D6C0D459F0EFEA19F8EE85C69C),
    (659,
     0x7751D21992F474217742856B04C84D415A890EE924185E215A210A3FA46BB5F7,
     0x2915A9C5B770C86CEDD327493F698C176371F6A14CAC5A2273A3C6481B237FEF,
     0x15135E1CB03124A5254DF16CA3ABDF40978AF563C609B6926C1DB8AEA2E11A8857593D467030D260A2DBFCBF18C505308C877ED7B8600BB8FFADD05379917CFE1F836DC4B0020BC1CFE166B),
    (660,
     0xDA8E56077327BC9EECDCCDE9FE7F12EB30EE76FDA91C66AEF404EECC8F38E646,
     0x236B8A5565E840CEF7958881BFEC77EE8ECA82AD5B50B972B7D2F9E831406E2B,
     0x130737F4EE6B903826FFE164D5469B9DE90A1D285FCA9353E455051A5D8CCDA9BC6F0A20EE3F7A5BD99910C566DF7EBC19A8C1BEE1FA52F594DAD4D5FA322DC4904F4D3AB65FE97D6C243D),
    (663,
     0x67E56125B29CED20F9F95522D412D67C80E3D628B8BFDDEA768117CBE79B25BB,
     0x608DFC157E3C23F44AA0FD883D02D2933C83EDCF066EA57F9167B7128D03DA21,
     0x8F2AFD0412BEEBD47259070AF685287A969A5CCCF735950707776F41660831F0C99A6E115AEB5A88E893F8E2525C351415C2EBBA1EF592BFF0963EE7AC0DB04376C1452B147A68D7DDDFE7),
    (664,
     0xDBF9ACEE719597DF425EBEDA201EC7D3B482EDC5526FADA1057379A5750FE134,
     0x81B464FCFC49EF7A35053571DA799C09BE4361C51A9E7465058CD5296A4F5262,
     0x20D632A077DA1FEAC5569403F11E7E836ED0975BB3F7D02C22F5120C6109070572339886C5DCA6497FF97415FDDEC66BC1B9A8567810E5C38941FB18EC8F619A014EA76FA5AD94BFAE33695),
    (665,
     0x0A51AEDA02F7D59DD31EEC20E95839F6ECDD01EF529327BB5CB229B7B78F1525,
     0x704967DF93FB862B3D38B18F4C6818AB6621C7D080D92CDD1F0092C0D7847903,
     0x2B8B1854BE09C015E2D6C932CE61A4D5E26220729F367BF1003A7727FD62D14F0495135BE9DCE8ACD3FDAFAC3DABBC88D36E3DC5BC5F7F5B1547A2404E3F78E14F37B4273130F94752923F),
    (668,
     0x4089F3ED3EA1E08D303F30A8509B3860529FBC8C544C9F66A69A66A41D969457,
     0x031826E5340CA993D9572FF62D3A6FB06A642B1EF0298D83CF3F0D56E4C18788,
     0x1F0E70D0048F4092D8BE7C8D34198B3167A1B5733785E87A2AFF2A2DA952893E3F280B598C122266F82430B2AF349CB3E85BA42EFAFCD83012A44AF37C471217A6298A43EAFD705A113263D),
    (673,
     0x76B2131ADB0BB3E7DB48277D95CE73E47EBA1E7CB6F801C0D20B71A38B6E6224,
     0x032E3CDAEF60E55B0A9E36E6CD287737196C5AF8120C47B2F79D24929979263A,
     0xE53EE5D29DA5CBC833B5D5385E2AAF1811EDD22A6AF38B21C2EE266CFE3C0CF2ED2F015DE3B5ACF7A9E5A520C91A3178A24BCA6BACEEBEC4C099B1691403FE133403C3D88AF1D8867938A),
    (675,
     0x218983614EC5971DF55F96C93DA89483CDCC4C46DEB8DE68F32A42B35C1384E1,
     0x2C396C5044A4953AB22A2D2247769741C5EDA54AD9C9AC97D6486B5F126DAC3E,
     0xAEC2D16AFAB6AAA6A0B7F1615AB5CCE992A522DAFB9029281E590266113E78502DE0BEE3B0D224B7AFE54AE8F6664E2C1F37638C828155BE27F5C5DAAD4240D87C4144BB1DE30089BBDA27),
    (679,
     0xF869B58C0851A65FBD6D332975F596A29D1A78CDBBF04A1B6DCA6C2730E04625,
     0x40DEE344FC6F5C72C18B1603E149949CA0CFB31BB8B91B09C3CBABB0C6A5BFF0,
     0x13E9CE8C8054C3141103160286A5A61FDD366D451AB96A1E7742530274B4CB1CEE6E4E044D04DC7300F2849B40E476EAFCCC41CB41369A96869934DED0847BBE7D1818E70DA35561EF5B649),
    (682,
     0x9BE2F2517E490B7F6164956AFB01AAE2E25650C5B5B5369BE0DA54C0467BC927,
     0x839D74375F43CECBCB1B40DDD1C50E1356952987A9959A0629BD474A5D445955,
     0x724F5C4BC9259689A82FF08CFBBB62EB1E7675E63B217991249404381D3983969DE9A32A1C0D9EE4269E6C17A8FBB7243716FC58984A5B8E1049F265448BCA0AAB259298B9174399BD2536),
    (687,
     0x3A7108E6A1256061FC25D58BCA534602E41C6B15156C15B871A516F0EC4A861D,
     0xDAAE2D02041CABB20191B5BEC17E7E88957BFCD766DF1226A183064E3C4393A6,
     0x1E0C89256E3D327A19342923E825E317844E18C40B47672F0F5DDBC9F9A72A4AAB74506235894F1721CFE65A51ED2F5A4B9110424F9C60AC0DC78C6383F860AFE684FFC80E174FDD714ADAB),
    (688,
     0xA5536B79F0C86CDA1F20CFB74FEDF391079EBB3025806C9F5C7E497C4C4D7CFB,
     0x129AAA25AA35DC231655DBCB37E654628C0990B2AE758BBA6A3E3C4F5B600012,
     0x1CF5628BD16C4C48495B79A65E29C43AEF6168CC3F802B524036E7F351CD5333EE1554E0D88626627C68D48DFB9A910160669FA1FEA7BC9668CCC0AE623BF8DB774C10B01A49594ED1581C8),
    (697,
     0x8FE25B38A2C74761A90ED08D4BCE768CF074282AE9560D31566AE43A182DDD36,
     0x6EE1E84A77C6AB78A2CDA1B32FBDFE2E51D66843271D15C73F8E1A821E4C23A2,
     0x1F4A3D7B87278539FBF8E784162BFE3417555853E700260DBD5CD7787C4823F7D5389C70DB33673BF03900B28428614B3E6F9CFDD8918BEB6A69618B0451A3B7E12EFF8949BF11ACC9FD6D4),
    (699,
     0x37CF0ED288ED8FEF4AE17BCFF6BFB8153E12BAB2A46D7E5D2E6FEB999793BEF8,
     0x092E7A5718EB0751C99254F4DDB5C278E17A417B21793339119A146DBBE3E0D3,
     0x1526AF3404C3F11AEB51791FD47832EA33483C469965E620A6966E5E216D836FCFD65377BCF13E145CD717C811B589A8EEDC7BB43DD22627CA5FE50F0F4F8A0E50F039F656F77F2E9018208),
    (700,
     0xED8FB84EA356E8571E6DE009AB1584B65D7E864911CF1792CD3D49A8E116BCF0,
     0xF709488603A187B877F752A6EBC8006E533AE71DB1D60E83D768C5984D8912FA,
     0x11CD44FE68E65BE1721B7586B4AEB10D04BC77F1E25DA8D2EA5B8DF4BC0ADDC4F562879688BCA6B5648690CB3933A7BA42F35F042E4ED0F1F92FD90452FEDF3157423A5B67C0EB6BC640BEC) ]

private def checkDeg2Pt (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (k, ax, ay, u) := w
  let J := jacSMul 10 k (Secp256k1.Gx, Secp256k1.Gy, 1)
  decide (1 ≤ k) && decide (k < 1024) &&
  decide (ax < Secp256k1.p) && decide (ay < Secp256k1.p) &&
  decide (0 < u) &&
  decide (J.2.2 % Secp256k1.p ≠ 0) &&
  decide (J.1 % Secp256k1.p = (ax * J.2.2 ^ 2) % Secp256k1.p) &&
  decide (J.2.1 % Secp256k1.p = (ay * J.2.2 ^ 3) % Secp256k1.p)

private theorem deg2Cert_valid : deg2Cert.all checkDeg2Pt = true := by decide

private theorem deg2Cert_length : deg2Cert.length = 258 := by decide

private def certSgn (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (w.2.2.1 % 2 == 1) == (w.1 % 2 == 1)

private def certCoeff (w : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  if certSgn w then (w.2.2.2 : ℤ) else -(w.2.2.2 : ℤ)

private def foldBalanceStep (pred : ℕ × ℕ × ℕ × ℕ → Bool) (acc : ℕ × ℕ)
    (w : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ :=
  if pred w then
    if certSgn w then (acc.1 + w.2.2.2, acc.2) else (acc.1, acc.2 + w.2.2.2)
  else acc

private def checkBalanceConst : Bool :=
  let res := deg2Cert.foldl (foldBalanceStep fun _ => true) (0, 0)
  decide (res.1 = res.2)

private def checkBalanceBit (b : ℕ) : Bool :=
  let res := deg2Cert.foldl (foldBalanceStep fun w => w.2.1.testBit b) (0, 0)
  decide (res.1 = res.2)

private theorem deg2Cert_const_bal : checkBalanceConst = true := by decide

private theorem deg2Cert_bits_bal : (List.range 256).all checkBalanceBit = true := by decide

private theorem deg2Pt_represents {k ax ay u : ℕ} (h : checkDeg2Pt (k, ax, ay, u) = true) :
    1 ≤ k ∧ k < 1024 ∧ k < Secp256k1.n ∧ ax < Secp256k1.p ∧ ay < Secp256k1.p ∧ 0 < u ∧
    (ptX k).val = ax ∧ (ptY k).val = ay ∧
    (∀ i : Fin 256, compressedXBits k i = ax.testBit i.val) ∧
    signFlipLabel k = certSgn (k, ax, ay, u) := by
  unfold checkDeg2Pt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hk1, hk1024⟩, haxp⟩, hayp⟩, hupos⟩, hZne_m⟩, hX_m⟩, hY_m⟩
  have h1024_lt_n : 1024 < Secp256k1.n := by decide
  have hkn : k < Secp256k1.n := lt_trans hk1024 h1024_lt_n
  have hrep := jacRep_smul_G 10 k (by omega)
  set J := jacSMul 10 k (Secp256k1.Gx, Secp256k1.Gy, 1) with hJ_def
  have hZne : (J.2.2 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    exact hZne_m (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ Secp256k1.p).mp h0))
  rcases hrep with ⟨hZ0, _⟩ | ⟨px, py, hns, _, hpt, hX, hY⟩
  · exact absurd hZ0 hZne
  · have hXc : (J.1 : ZMod Secp256k1.p) = (ax : ZMod Secp256k1.p) * (J.2.2 : ZMod Secp256k1.p) ^ 2 := by
      have h1 : (J.1 : ZMod Secp256k1.p) = ((ax * J.2.2 ^ 2 : ℕ) : ZMod Secp256k1.p) := by
        rw [← ZMod.natCast_mod J.1 Secp256k1.p, ← ZMod.natCast_mod (ax * J.2.2 ^ 2) Secp256k1.p, hX_m]
      simpa only [Nat.cast_mul, Nat.cast_pow] using h1
    have hYc : (J.2.1 : ZMod Secp256k1.p) = (ay : ZMod Secp256k1.p) * (J.2.2 : ZMod Secp256k1.p) ^ 3 := by
      have h1 : (J.2.1 : ZMod Secp256k1.p) = ((ay * J.2.2 ^ 3 : ℕ) : ZMod Secp256k1.p) := by
        rw [← ZMod.natCast_mod J.2.1 Secp256k1.p, ← ZMod.natCast_mod (ay * J.2.2 ^ 3) Secp256k1.p, hY_m]
      simpa only [Nat.cast_mul, Nat.cast_pow] using h1
    have hpx : px = (ax : ZMod Secp256k1.p) :=
      mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc)
    have hpy : py = (ay : ZMod Secp256k1.p) :=
      mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc)
    have hptX : ptX k = (ax : ZMod Secp256k1.p) := by
      unfold ptX; rw [hpt]; exact hpx
    have hptY : ptY k = (ay : ZMod Secp256k1.p) := by
      unfold ptY; rw [hpt]; exact hpy
    have hpx_val : (ptX k).val = ax := by rw [hptX, ZMod.val_natCast_of_lt haxp]
    have hpy_val : (ptY k).val = ay := by rw [hptY, ZMod.val_natCast_of_lt hayp]
    refine ⟨hk1, hk1024, hkn, haxp, hayp, hupos, hpx_val, hpy_val, ?_, ?_⟩
    · intro i
      unfold compressedXBits encodeCompressedSecp
      simp only [Fin.val_castSucc, i.isLt, ↓reduceIte, hpx_val]
    · unfold signFlipLabel compressedSignBit encodeCompressedSecp certSgn
      simp only [lt_self_iff_false, ↓reduceIte, hpy_val]
      rfl

private theorem foldBalance_diff (pred : ℕ × ℕ × ℕ × ℕ → Bool) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (sp sn : ℕ),
      let res := L.foldl (foldBalanceStep pred) (sp, sn)
      (res.1 : ℤ) - (res.2 : ℤ) =
        ((sp : ℤ) - (sn : ℤ)) + (L.map fun w => if pred w then certCoeff w else 0).sum
  | [], sp, sn => by simp
  | w :: rest, sp, sn => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldBalance_diff pred rest]
      unfold foldBalanceStep certCoeff
      by_cases hp : pred w = true
      · simp only [hp, ↓reduceIte]
        cases hs : certSgn w
        · simp only [Bool.false_eq_true, ↓reduceIte]
          push_cast; ring
        · simp only [↓reduceIte]
          push_cast; ring
      · have hpf : pred w = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        ring

private theorem list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℤ) :
    (L.map f).sum = ∑ j : Fin L.length, f (L[j.val]) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih]
      rfl

/-- **No Linear `x`-Bit Interaction With `y`-Parity (`secp256k1_lsb_ptf_no_linear_sign_interaction`):**
For ANY *completely unrestricted* `P₀ : (Fin 256 → Bool) → ℤ` (arbitrary degree up to `256`!) and
ANY unbounded linear weights `w₀ : ℤ`, `w : Fin 256 → ℤ`, and threshold `θ : ℤ`, the threshold
function `decide (θ ≤ P₀(x) + b₂₅₆ · (w₀ + ∑ wᵢ xᵢ))` CANNOT compute `secp256k1` private-key
`lsb(k)` on `Icc 1 (n - 1)`! Proved directly via `farkas_threshold_obstruction` on the 258-point
kernel-verified Farkas certificate `deg2Cert`. -/
theorem secp256k1_lsb_ptf_no_linear_sign_interaction
    (P₀ : (Fin 256 → Bool) → ℤ) (w₀ : ℤ) (w : Fin 256 → ℤ) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P₀ (compressedXBits k) +
        (if compressedSignBit k then
          w₀ + ∑ i : Fin 256, if compressedXBits k i then w i else 0
        else 0)) =
      decide (k % 2 = 1) := by
  intro hcomp
  let Pfun : (Fin 256 → Bool) → Bool → ℤ := fun xb b =>
    P₀ xb + if b then w₀ + ∑ i : Fin 256, if xb i then w i else 0 else 0
  have hsep : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalFeatureLTF (fun m (i : Fin 256) => boolToInt (compressedXBits m i)) w (-w₀) k =
        signFlipLabel k := by
    intro k hk
    have hdiff := (general_derivative_sign_separation Pfun θ hcomp hk).2.2
    have hΔ : Pfun (compressedXBits k) true - Pfun (compressedXBits k) false =
        w₀ + ∑ i : Fin 256, w i * boolToInt (compressedXBits k i) := by
      simp only [Pfun, ↓reduceIte, Bool.false_eq_true, add_zero, add_sub_cancel_left]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases compressedXBits k i <;> simp [boolToInt]
    rw [hΔ] at hdiff
    unfold evalFeatureLTF
    rw [← hdiff]
    dsimp only
    exact decide_eq_decide.mpr (by omega)
  let m : ℕ := deg2Cert.length
  let xs : Fin m → ℕ := fun j => (deg2Cert[j.val]).1
  let ys : Fin m → Bool := fun j => signFlipLabel (xs j)
  let cs : Fin m → ℤ := fun j => certCoeff (deg2Cert[j.val])
  have hvalid_j : ∀ j : Fin m, checkDeg2Pt (deg2Cert[j.val]) = true := fun j =>
    List.all_eq_true.mp deg2Cert_valid _ (List.getElem_mem j.isLt)
  have hsum0 : (∑ j : Fin m, cs j) = 0 := by
    have hbal := foldBalance_diff (fun _ => true) deg2Cert 0 0
    have heq : (deg2Cert.foldl (foldBalanceStep fun _ => true) (0, 0)).1 =
        (deg2Cert.foldl (foldBalanceStep fun _ => true) (0, 0)).2 :=
      of_decide_eq_true deg2Cert_const_bal
    simp only [heq, sub_self, Nat.cast_zero, zero_add, ↓reduceIte] at hbal
    have hlist := list_map_sum_eq_fin_sum deg2Cert certCoeff
    rw [hlist] at hbal
    exact hbal.symm
  have hbal_bits : ∀ i : Fin 256,
      (∑ j : Fin m, cs j * boolToInt (compressedXBits (xs j) i)) = 0 := by
    intro i
    have hi_mem : i.val ∈ List.range 256 := List.mem_range.mpr i.isLt
    have hchk := List.all_eq_true.mp deg2Cert_bits_bal i.val hi_mem
    unfold checkBalanceBit at hchk
    have heq := of_decide_eq_true hchk
    have hdiff := foldBalance_diff (fun w => w.2.1.testBit i.val) deg2Cert 0 0
    simp only [heq, sub_self, Nat.cast_zero, zero_add] at hdiff
    have hlist := list_map_sum_eq_fin_sum deg2Cert
      (fun w => if w.2.1.testBit i.val then certCoeff w else 0)
    rw [hlist] at hdiff
    have hcongr : (∑ j : Fin m, cs j * boolToInt (compressedXBits (xs j) i)) =
        ∑ j : Fin m, if (deg2Cert[j.val]).2.1.testBit i.val then certCoeff (deg2Cert[j.val]) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrep := deg2Pt_represents (hvalid_j j)
      have hbit : compressedXBits (xs j) i = (deg2Cert[j.val]).2.1.testBit i.val := hrep.2.2.2.2.2.2.2.2.1 i
      rw [hbit]
      cases (deg2Cert[j.val]).2.1.testBit i.val <;> simp [boolToInt, cs]
    rw [hcongr]
    exact hdiff.symm
  have hsign : ∀ j : Fin m, (ys j = true → 0 ≤ cs j) ∧ (ys j = false → cs j ≤ 0) := by
    intro j
    have hrep := deg2Pt_represents (hvalid_j j)
    have hys : ys j = certSgn (deg2Cert[j.val]) := hrep.2.2.2.2.2.2.2.2.2
    have hupos : 0 < (deg2Cert[j.val]).2.2.2 := hrep.2.2.2.2.2.1
    constructor
    · intro ht
      rw [hys] at ht
      simp only [cs, certCoeff, ht, ↓reduceIte]
      omega
    · intro hf
      rw [hys] at hf
      simp only [cs, certCoeff, hf, Bool.false_eq_true, ↓reduceIte]
      omega
  have hne : ∃ j : Fin m, cs j ≠ 0 := by
    have hm_pos : 0 < m := by change 0 < deg2Cert.length; rw [deg2Cert_length]; decide
    refine ⟨⟨0, hm_pos⟩, ?_⟩
    have hrep := deg2Pt_represents (hvalid_j ⟨0, hm_pos⟩)
    have hupos : 0 < (deg2Cert[0]).2.2.2 := hrep.2.2.2.2.2.1
    dsimp only [cs, certCoeff]
    split_ifs <;> omega
  refine farkas_threshold_obstruction
    (fun k (i : Fin 256) => boolToInt (compressedXBits k i)) w (-w₀) xs ys cs
    hbal_bits hsum0 hsign hne ?_
  intro j
  have hrep := deg2Pt_represents (hvalid_j j)
  have hmem : xs j ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
    Finset.mem_Icc.mpr ⟨hrep.1, Nat.le_sub_one_of_lt hrep.2.2.1⟩
  exact hsep (xs j) hmem

/-- **Unconditional Degree-2 PTF Impossibility on Bitcoin's `secp256k1`
(`secp256k1_lsb_not_in_deg2_PTF`):**
NO multivariate integer polynomial `P : MvPolynomial (Fin 257) ℤ` of total degree `≤ 2` (with
arbitrary unbounded integer weights on all `33,154` monomials!) and NO threshold `θ : ℤ` computes
`secp256k1` private-key `lsb(k)` on compressed public keys `Icc 1 (n - 1)`. -/
theorem secp256k1_lsb_not_in_deg2_PTF
    (P : MvPolynomial (Fin 257) ℤ) (hdeg : P.totalDegree ≤ 2) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalPTF P θ (encodeCompressedSecp k) = decide (k % 2 = 1) := by
  intro hcomp
  obtain ⟨hdegΔ, hsepΔ⟩ := ptf_derivative_sign_separation P hdeg θ hcomp
  have hdeg1 : (polyDiffLast P).totalDegree ≤ 1 := by omega
  obtain ⟨w, c, hlin⟩ := deg1_mvPoly_affine (polyDiffLast P) hdeg1
  let P₀ : (Fin 256 → Bool) → ℤ := fun xb =>
    P.eval (fun j => boolToInt (Fin.snoc (α := fun _ => Bool) xb false j))
  refine secp256k1_lsb_ptf_no_linear_sign_interaction P₀ c w θ ?_
  intro k hk
  have hk_eq := hcomp k hk
  unfold evalPTF at hk_eq
  rw [encodeCompressedSecp_eq_snoc k] at hk_eq
  have hev := eval_polyDiffLast P (compressedXBits k)
  rw [hlin (compressedXBits k)] at hev
  cases hsb : compressedSignBit k
  · simp only [hsb, Bool.false_eq_true, ↓reduceIte, add_zero] at hk_eq ⊢
    exact hk_eq
  · simp only [hsb, ↓reduceIte] at hk_eq ⊢
    have hsum : P₀ (compressedXBits k) +
        (c + ∑ i : Fin 256, if compressedXBits k i then w i else 0) =
        P.eval (fun j => boolToInt (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true j)) := by
      dsimp only [P₀]
      omega
    rw [hsum]
    exact hk_eq

/-- **Unconditional PTF Degree Lower Bound (`secp256k1_lsb_ptf_degree_ge_3`):**
Every multivariate integer PTF `(P : MvPolynomial (Fin 257) ℤ, θ : ℤ)` computing Bitcoin's
`secp256k1` private-key `lsb(k)` on `Icc 1 (n - 1)` MUST have **`3 ≤ P.totalDegree`**! -/
theorem secp256k1_lsb_ptf_degree_ge_3
    (P : MvPolynomial (Fin 257) ℤ) (θ : ℤ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalPTF P θ (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    3 ≤ P.totalDegree := by
  by_contra hlt
  exact secp256k1_lsb_not_in_deg2_PTF P (by omega) θ hcomp

/-! ### Support-`≥ 3` Sign-Interaction Floor (Arbitrary Degree `d ≤ 257`, Killing All `2`-Junta `ΔP`) -/

private def fullMask256 : ℕ := 2 ^ 256 - 1

private def deg2Prefix25 : List (ℕ × ℕ × ℕ × ℕ) := deg2Cert.take 25

private def twoJuntaBitMask (ws : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ) (va : Bool) (isPos : Bool)
    (vb : Bool) : ℕ :=
  ws.foldl (fun acc w =>
    if certSgn w == isPos && w.2.1.testBit a == va then
      acc ||| (if vb then w.2.1 else fullMask256 ^^^ w.2.1)
    else acc) 0

private def checkTwoJuntaAt (ws : List (ℕ × ℕ × ℕ × ℕ)) (a : ℕ) : Bool :=
  let m01 := twoJuntaBitMask ws a false true true &&& twoJuntaBitMask ws a false false true
  let m00 := twoJuntaBitMask ws a false true false &&& twoJuntaBitMask ws a false false false
  let m11 := twoJuntaBitMask ws a true true true &&& twoJuntaBitMask ws a true false true
  let m10 := twoJuntaBitMask ws a true true false &&& twoJuntaBitMask ws a true false false
  decide ((m01 ||| m00 ||| m11 ||| m10) &&& fullMask256 = fullMask256)

private theorem deg2Prefix25_twoJunta_all :
    (List.range 256).all (checkTwoJuntaAt deg2Prefix25) = true := by decide

private theorem testBit_twoJuntaBitMask_false (ws : List (ℕ × ℕ × ℕ × ℕ))
    (a b : ℕ) (hb : b < 256) (va isPos vb : Bool) (init : ℕ)
    (hinit : init.testBit b = false)
    (hno : ∀ w ∈ ws, ¬ (certSgn w = isPos ∧ w.2.1.testBit a = va ∧ w.2.1.testBit b = vb)) :
    (ws.foldl (fun acc w =>
      if certSgn w == isPos && w.2.1.testBit a == va then
        acc ||| (if vb then w.2.1 else fullMask256 ^^^ w.2.1)
      else acc) init).testBit b = false := by
  induction ws generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      simp only [List.foldl_cons]
      apply ih
      · by_cases hcond : (certSgn hd == isPos && hd.2.1.testBit a == va) = true
        · simp only [hcond, ↓reduceIte, Nat.testBit_or, hinit, Bool.false_or]
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hne : hd.2.1.testBit b ≠ vb := fun hvb =>
            hno hd List.mem_cons_self ⟨hcond.1, hcond.2, hvb⟩
          have hfull : fullMask256.testBit b = true := by
            unfold fullMask256
            rw [Nat.testBit_two_pow_sub_one]
            exact decide_eq_true hb
          cases vb
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, hfull]
            cases hbit : hd.2.1.testBit b
            · exact absurd hbit hne
            · rfl
          · simp only [↓reduceIte]
            cases hbit : hd.2.1.testBit b
            · rfl
            · exact absurd hbit hne
        · rw [ite_eq_right_iff.mpr fun hc => absurd hc hcond]
          exact hinit
      · intro w hw
        exact hno w (List.mem_cons_of_mem _ hw)

private theorem exists_twoJunta_witness_of_mask {a b : ℕ} (hb : b < 256) (va isPos vb : Bool)
    (hmask : (twoJuntaBitMask deg2Prefix25 a va isPos vb).testBit b = true) :
    ∃ w ∈ deg2Cert, certSgn w = isPos ∧ w.2.1.testBit a = va ∧ w.2.1.testBit b = vb := by
  by_contra hnone
  have hno : ∀ w ∈ deg2Prefix25,
      ¬ (certSgn w = isPos ∧ w.2.1.testBit a = va ∧ w.2.1.testBit b = vb) := by
    intro w hw hprop
    exact hnone ⟨w, List.mem_of_mem_take hw, hprop⟩
  have hf := testBit_twoJuntaBitMask_false deg2Prefix25 a b hb va isPos vb 0
    (Nat.zero_testBit b) hno
  change (twoJuntaBitMask deg2Prefix25 a va isPos vb).testBit b = false at hf
  rw [hmask] at hf
  exact Bool.noConfusion hf

private theorem exists_two_bit_signFlip_collision (a b : Fin 256) :
    ∃ (k₁ k₂ : ℕ),
      k₁ ∈ Finset.Icc 1 (Secp256k1.n - 1) ∧
      k₂ ∈ Finset.Icc 1 (Secp256k1.n - 1) ∧
      compressedXBits k₁ a = compressedXBits k₂ a ∧
      compressedXBits k₁ b = compressedXBits k₂ b ∧
      signFlipLabel k₁ = true ∧
      signFlipLabel k₂ = false := by
  have ha_mem : a.val ∈ List.range 256 := List.mem_range.mpr a.isLt
  have hchk := List.all_eq_true.mp deg2Prefix25_twoJunta_all a.val ha_mem
  unfold checkTwoJuntaAt at hchk
  have heq := of_decide_eq_true hchk
  have htb := congrArg (fun m => m.testBit b.val) heq
  have hfull : fullMask256.testBit b.val = true := by
    unfold fullMask256
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true b.isLt
  rw [Nat.testBit_and, hfull, Bool.and_true] at htb
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at htb
  have hpair : ∃ va vb : Bool,
      (twoJuntaBitMask deg2Prefix25 a.val va true vb).testBit b.val = true ∧
      (twoJuntaBitMask deg2Prefix25 a.val va false vb).testBit b.val = true := by
    rcases htb with ((h01 | h00) | h11) | h10
    · exact ⟨false, true, h01⟩
    · exact ⟨false, false, h00⟩
    · exact ⟨true, true, h11⟩
    · exact ⟨true, false, h10⟩
  rcases hpair with ⟨va, vb, hpos_m, hneg_m⟩
  obtain ⟨w₁, hw₁, hs₁, ha₁, hb₁⟩ := exists_twoJunta_witness_of_mask b.isLt va true vb hpos_m
  obtain ⟨w₂, hw₂, hs₂, ha₂, hb₂⟩ := exists_twoJunta_witness_of_mask b.isLt va false vb hneg_m
  have hrep₁ := deg2Pt_represents (List.all_eq_true.mp deg2Cert_valid w₁ hw₁)
  have hrep₂ := deg2Pt_represents (List.all_eq_true.mp deg2Cert_valid w₂ hw₂)
  refine ⟨w₁.1, w₂.1,
    Finset.mem_Icc.mpr ⟨hrep₁.1, Nat.le_sub_one_of_lt hrep₁.2.2.1⟩,
    Finset.mem_Icc.mpr ⟨hrep₂.1, Nat.le_sub_one_of_lt hrep₂.2.2.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [hrep₁.2.2.2.2.2.2.2.2.1 a, hrep₂.2.2.2.2.2.2.2.2.1 a, ha₁, ha₂]
  · rw [hrep₁.2.2.2.2.2.2.2.2.1 b, hrep₂.2.2.2.2.2.2.2.2.1 b, hb₁, hb₂]
  · rw [hrep₁.2.2.2.2.2.2.2.2.2, hs₁]
  · rw [hrep₂.2.2.2.2.2.2.2.2.2, hs₂]

/-- **No `2`-Bit `y`-Parity Interaction (Arbitrary Degree `d ≤ 257`!):**
For ANY unrestricted `P₀ : (Fin 256 → Bool) → ℤ`, ANY pair of `x`-coordinate bits `a b : Fin 256`,
ANY unrestricted interaction function `g : Bool → Bool → ℤ` (including nonlinear `x_a * x_b`!), and
ANY threshold `θ : ℤ`, `decide (θ ≤ P₀(x) + (if y_par then g(x_a, x_b) else 0))` CANNOT compute
`secp256k1` private-key `lsb(k)` on `Icc 1 (n - 1)`. -/
theorem secp256k1_lsb_ptf_no_two_x_interaction
    (P₀ : (Fin 256 → Bool) → ℤ) (a b : Fin 256) (g : Bool → Bool → ℤ) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P₀ (compressedXBits k) +
        (if compressedSignBit k then g (compressedXBits k a) (compressedXBits k b) else 0)) =
      decide (k % 2 = 1) := by
  intro hcomp
  obtain ⟨k₁, k₂, hk₁, hk₂, ha_eq, hb_eq, hsf₁, hsf₂⟩ := exists_two_bit_signFlip_collision a b
  let Pfun : (Fin 256 → Bool) → Bool → ℤ := fun xb s =>
    P₀ xb + if s then g (xb a) (xb b) else 0
  have h1 := (general_derivative_sign_separation Pfun θ hcomp hk₁).1 hsf₁
  have h2 := (general_derivative_sign_separation Pfun θ hcomp hk₂).2.1 hsf₂
  simp only [Pfun, ↓reduceIte, Bool.false_eq_true, add_zero, add_sub_cancel_left] at h1 h2
  rw [ha_eq, hb_eq] at h1
  omega

/-- **No `1`-Bit `y`-Parity Interaction (`P₀(x) + b₂₅₆ · (w₀ + wₐ · xₐ)` or arbitrary `g(xₐ)`):**
Direct specialization of `secp256k1_lsb_ptf_no_two_x_interaction` with `b = a`. -/
theorem secp256k1_lsb_ptf_no_one_x_interaction
    (P₀ : (Fin 256 → Bool) → ℤ) (a : Fin 256) (g : Bool → ℤ) (θ : ℤ) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P₀ (compressedXBits k) +
        (if compressedSignBit k then g (compressedXBits k a) else 0)) =
      decide (k % 2 = 1) :=
  secp256k1_lsb_ptf_no_two_x_interaction P₀ a a (fun u _ => g u) θ

/-- **Support-`≥ 3` Sign-Interaction Floor (Arbitrary Degree):**
For ANY threshold function `decide (θ ≤ P(x_bits, y_par))` (completely unrestricted `P` of
arbitrary degree up to `257`!) computing `secp256k1` `lsb(k)` on `Icc 1 (n - 1)`, if its
sign-flip derivative `ΔP(x) := P x true - P x false` depends only on coordinates in `S : Finset (Fin 256)`,
then **`3 ≤ S.card`**! -/
theorem secp256k1_lsb_ptf_sign_interaction_support_ge_3
    (P : (Fin 256 → Bool) → Bool → ℤ) (θ : ℤ) (S : Finset (Fin 256))
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      decide (θ ≤ P (compressedXBits k) (compressedSignBit k)) = decide (k % 2 = 1))
    (hdep : ∀ x y : Fin 256 → Bool, (∀ i ∈ S, x i = y i) →
      P x true - P x false = P y true - P y false) :
    3 ≤ S.card := by
  by_contra hlt
  have hle2 : S.card ≤ 2 := by omega
  have hex_pair : ∃ a b : Fin 256, S ⊆ {a, b} := by
    by_cases h0 : S = ∅
    · subst h0; exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, Finset.empty_subset _⟩
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases h1 : (S.erase a) = ∅
      · refine ⟨a, a, fun i hi => ?_⟩
        by_cases hia : i = a
        · subst hia; simp
        · exfalso
          have hmem : i ∈ S.erase a := Finset.mem_erase.mpr ⟨hia, hi⟩
          rw [h1] at hmem; simp at hmem
      · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
        refine ⟨a, b, fun i hi => ?_⟩
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hsub3 : ({a, b, i} : Finset (Fin 256)) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hcard3 : ({a, b, i} : Finset (Fin 256)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hnot.2]
          · simp [Ne.symm hba, Ne.symm hnot.1]
        have hle := Finset.card_le_card hsub3
        omega
  rcases hex_pair with ⟨a, b, hSab⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, ha_eq, hb_eq, hsf₁, hsf₂⟩ := exists_two_bit_signFlip_collision a b
  have hagree : ∀ i ∈ S, compressedXBits k₁ i = compressedXBits k₂ i := by
    intro i hi
    have hmem := hSab hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ha_eq
    · exact hb_eq
  have h1 := (general_derivative_sign_separation P θ hcomp hk₁).1 hsf₁
  have h2 := (general_derivative_sign_separation P θ hcomp hk₂).2.1 hsf₂
  have hΔeq := hdep (compressedXBits k₁) (compressedXBits k₂) hagree
  omega

/-! ### Concrete Quantitative Error Upgrade (`123 ≤ errorCount`) From Verified Certificate -/

private def checkStrictlyIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkStrictlyIncreasing (b :: rest)

private theorem deg2Cert_ks_strictlyIncreasing :
    checkStrictlyIncreasing (deg2Cert.map Prod.fst) = true := by decide

private theorem deg2Cert_even_count :
    (deg2Cert.filter fun w => !certSgn w).length = 135 := by decide

private theorem deg2Cert_odd_count :
    (deg2Cert.filter fun w => certSgn w).length = 123 := by decide

private theorem nodup_of_strictlyIncreasing :
    ∀ L : List ℕ, checkStrictlyIncreasing L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
      simp only [checkStrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      have htail := nodup_of_strictlyIncreasing (b :: rest) h.2
      have hgt : ∀ x ∈ b :: rest, a < x := by
        have hge_all : ∀ (M : List ℕ) (u : ℕ), checkStrictlyIncreasing (u :: M) = true →
            ∀ x ∈ u :: M, u ≤ x := by
          intro M
          induction M with
          | nil => intro u _ x hx; simp at hx; subst hx; exact le_refl _
          | cons c tl ih =>
              intro u hinc x hx
              simp only [checkStrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at hinc
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_refl _
              · exact le_trans (le_of_lt hinc.1) (ih c hinc.2 x hx')
        intro x hx
        exact lt_of_lt_of_le h.1 (hge_all rest b h.2 x hx)
      rw [List.nodup_cons]
      exact ⟨fun ha => lt_irrefl a (hgt a ha), htail⟩

/-- **Quantitative Negation-Class Cardinality Floor (`123 ≤ min E₀.card E₁.card`):**
From the 258 distinct kernel-verified multiples `1 ≤ k < 1024 ≤ (n - 1) / 2` in `deg2Cert`
(`135` in `secpNegationEvenClass` and `123` in `secpNegationOddClass`), EVERY approximate
additive-sign PTF `P₀(x) + w_sign * y_parity` — and EVERY depth-1 `TC⁰` circuit `TC0Circuit 257 1`
— makes at least **`123`** errors on `Icc 1 (n - 1)`! -/
theorem deg2Cert_negation_classes_ge_123 :
    123 ≤ min secpNegationEvenClass.card secpNegationOddClass.card := by
  have hnod : (deg2Cert.map Prod.fst).Nodup :=
    nodup_of_strictlyIncreasing _ deg2Cert_ks_strictlyIncreasing
  have h1024_le : 1024 ≤ (Secp256k1.n - 1) / 2 := by decide
  have hsub_even : ((deg2Cert.filter fun w => !certSgn w).map Prod.fst).toFinset ⊆
      secpNegationEvenClass := by
    intro k hk
    rw [List.mem_toFinset, List.mem_map] at hk
    rcases hk with ⟨w, hw, rfl⟩
    rw [List.mem_filter] at hw
    have hrep := deg2Pt_represents (List.all_eq_true.mp deg2Cert_valid w hw.1)
    rw [secpNegationEvenClass, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hrep.1, by omega⟩, ?_⟩
    have hsf : certSgn w = false := Bool.eq_false_iff.mpr (by simpa using hw.2)
    unfold certSgn at hsf
    rw [hrep.2.2.2.2.2.2.2.1]
    have hm1 := Nat.mod_two_eq_zero_or_one w.1
    have hm2 := Nat.mod_two_eq_zero_or_one w.2.2.1
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2] at hsf ⊢
  have hsub_odd : ((deg2Cert.filter fun w => certSgn w).map Prod.fst).toFinset ⊆
      secpNegationOddClass := by
    intro k hk
    rw [List.mem_toFinset, List.mem_map] at hk
    rcases hk with ⟨w, hw, rfl⟩
    rw [List.mem_filter] at hw
    have hrep := deg2Pt_represents (List.all_eq_true.mp deg2Cert_valid w hw.1)
    rw [secpNegationOddClass, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hrep.1, by omega⟩, ?_⟩
    have hsf : certSgn w = true := hw.2
    unfold certSgn at hsf
    rw [hrep.2.2.2.2.2.2.2.1]
    have hm1 := Nat.mod_two_eq_zero_or_one w.1
    have hm2 := Nat.mod_two_eq_zero_or_one w.2.2.1
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2] at hsf ⊢
  have hnod_even : ((deg2Cert.filter fun w => !certSgn w).map Prod.fst).Nodup :=
    hnod.sublist (List.filter_sublist.map Prod.fst)
  have hnod_odd : ((deg2Cert.filter fun w => certSgn w).map Prod.fst).Nodup :=
    hnod.sublist (List.filter_sublist.map Prod.fst)
  have heven_ge : 135 ≤ secpNegationEvenClass.card := by
    have hcard := Finset.card_le_card hsub_even
    rw [List.toFinset_card_of_nodup hnod_even, List.length_map, deg2Cert_even_count] at hcard
    exact hcard
  have hodd_ge : 123 ≤ secpNegationOddClass.card := by
    have hcard := Finset.card_le_card hsub_odd
    rw [List.toFinset_card_of_nodup hnod_odd, List.length_map, deg2Cert_odd_count] at hcard
    exact hcard
  exact le_min (by omega) hodd_ge

/-- Every approximate additive-sign PTF (and hence every `LTF` / `TC0Circuit 257 1`) makes at least
`123` errors on `Icc 1 (n - 1)`. -/
theorem secp256k1_lsb_additive_ptf_error_ge_123
    (P₀ : (Fin 256 → Bool) → ℤ) (w_sign θ : ℤ) :
    123 ≤ ((Finset.Icc 1 (Secp256k1.n - 1)).filter fun k =>
      decide (θ ≤ P₀ (fun i : Fin 256 => encodeCompressedSecp k i.castSucc) +
        (if encodeCompressedSecp k ⟨256, by decide⟩ then w_sign else 0)) ≠
      decide (k % 2 = 1)).card :=
  le_trans deg2Cert_negation_classes_ge_123
    (secp256k1_lsb_additive_ptf_error_lower_bound P₀ w_sign θ)

/-! ## 6. Sharpness / Non-Vacuity Witness: Degree-2 PTF Separating the 4 GLV Witnesses -/

/-- Explicit degree-`2` integer polynomial `1 - 2·x₀ - 2·b₂₅₆ + 4·x₀·b₂₅₆` separating all four
GLV witness points `{1, n - 1, lam, n - lam}` on Bitcoin's `secp256k1`. -/
noncomputable def glvSepPoly : MvPolynomial (Fin 257) ℤ :=
  1 - 2 * MvPolynomial.X ⟨0, by decide⟩ - 2 * MvPolynomial.X ⟨256, by decide⟩ +
    4 * MvPolynomial.X ⟨0, by decide⟩ * MvPolynomial.X ⟨256, by decide⟩

theorem glvSepPoly_totalDegree_le_two : glvSepPoly.totalDegree ≤ 2 := by
  unfold glvSepPoly
  have h1 : (1 : MvPolynomial (Fin 257) ℤ).totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree_one]; omega
  have h2 : (2 * MvPolynomial.X (⟨0, by decide⟩ : Fin 257) : MvPolynomial (Fin 257) ℤ).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hC : (2 : MvPolynomial (Fin 257) ℤ).totalDegree = 0 := MvPolynomial.totalDegree_C 2
    rw [hC, MvPolynomial.totalDegree_X]; omega
  have h3 : (2 * MvPolynomial.X (⟨256, by decide⟩ : Fin 257) : MvPolynomial (Fin 257) ℤ).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hC : (2 : MvPolynomial (Fin 257) ℤ).totalDegree = 0 := MvPolynomial.totalDegree_C 2
    rw [hC, MvPolynomial.totalDegree_X]; omega
  have h4 : (4 * MvPolynomial.X (⟨0, by decide⟩ : Fin 257) *
      MvPolynomial.X (⟨256, by decide⟩ : Fin 257) : MvPolynomial (Fin 257) ℤ).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h4a : (4 * MvPolynomial.X (⟨0, by decide⟩ : Fin 257) : MvPolynomial (Fin 257) ℤ).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hC : (4 : MvPolynomial (Fin 257) ℤ).totalDegree = 0 := MvPolynomial.totalDegree_C 4
      rw [hC, MvPolynomial.totalDegree_X]
    rw [MvPolynomial.totalDegree_X]; omega
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ h4)
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ h3)
  exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le h1 h2)

private theorem compressedXBits_one_zero : compressedXBits 1 0 = false := by
  unfold compressedXBits encodeCompressedSecp ptX
  rw [one_nsmul]
  change ((Secp256k1.Gx : ZMod Secp256k1.p).val).testBit 0 = false
  rw [ZMod.val_natCast_of_lt (by decide : Secp256k1.Gx < Secp256k1.p)]
  decide

private theorem compressedXBits_lam_zero :
    compressedXBits Secp256k1.lam 0 = true := by
  unfold compressedXBits encodeCompressedSecp ptX
  rw [Secp256k1.glv_on_G]
  change (((Secp256k1.beta * Secp256k1.Gx : ℕ) : ZMod Secp256k1.p).val).testBit 0 = true
  rw [ZMod.val_natCast]
  decide

/-- **Sharpness / Non-Vacuity Witness (`glv_four_points_separable_by_deg2_ptf`):**
The 4-point GLV witness set `{1, n - 1, lam, n - lam}` that unconditionally kills every
additive-sign PTF, every `LTF`, and every depth-1 `TC⁰` circuit IS cleanly separated by the tiny
degree-`2` PTF `1 - 2·x₀ - 2·b₂₅₆ + 4·x₀·b₂₅₆` (equivalently `P₀(x) + b₂₅₆ · (-2 + 4·x₀)` with
threshold `0`). This proves the 4-witness obstruction is sharp for additive-sign PTFs and explains
constructively why larger concrete `secp256k1` witness sets (`deg2Prefix25` for support `≥ 3`,
`deg2Cert` for full degree-`2` Farkas refutation) are strictly required for higher-order PTFs! -/
theorem glv_four_points_separable_by_deg2_ptf :
    glvSepPoly.totalDegree ≤ 2 ∧
    let P₀ : (Fin 256 → Bool) → ℤ := fun xb => 1 - 2 * boolToInt (xb ⟨0, by decide⟩)
    let w₀ : ℤ := -2
    let wₐ : ℤ := 4
    let a : Fin 256 := ⟨0, by decide⟩
    let θ : ℤ := 0
    ∀ k ∈ ({1, Secp256k1.n - 1, Secp256k1.lam, Secp256k1.n - Secp256k1.lam} : Finset ℕ),
      evalPTF glvSepPoly θ (encodeCompressedSecp k) = decide (k % 2 = 1) ∧
      decide (θ ≤ P₀ (compressedXBits k) +
        (if compressedSignBit k then w₀ + wₐ * boolToInt (compressedXBits k a) else 0)) =
        decide (k % 2 = 1) := by
  refine ⟨glvSepPoly_totalDegree_le_two, ?_⟩
  intro P₀ w₀ wₐ a θ k hk
  have heq_form : evalPTF glvSepPoly θ (encodeCompressedSecp k) =
      decide (θ ≤ P₀ (compressedXBits k) +
        (if compressedSignBit k then w₀ + wₐ * boolToInt (compressedXBits k a) else 0)) := by
    unfold evalPTF glvSepPoly
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, MvPolynomial.eval_X]
    change decide (0 ≤ 1 - 2 * boolToInt (compressedXBits k ⟨0, by decide⟩) -
        2 * boolToInt (compressedSignBit k) +
        4 * boolToInt (compressedXBits k ⟨0, by decide⟩) * boolToInt (compressedSignBit k)) =
      decide (0 ≤ (1 - 2 * boolToInt (compressedXBits k ⟨0, by decide⟩)) +
        (if compressedSignBit k then -2 + 4 * boolToInt (compressedXBits k ⟨0, by decide⟩) else 0))
    cases compressedSignBit k <;> cases compressedXBits k ⟨0, by decide⟩ <;> simp [boolToInt]
  rw [heq_form]
  suffices h : decide (θ ≤ P₀ (compressedXBits k) +
      (if compressedSignBit k then w₀ + wₐ * boolToInt (compressedXBits k a) else 0)) =
      decide (k % 2 = 1) from ⟨h, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have ha0 : a = 0 := rfl
  rcases hk with rfl | rfl | rfl | rfl
  · simp [P₀, θ, compressedXBits_one_zero, compressedSignBit_one, boolToInt]
  · rw [compressedXBits_neg (by decide) (by decide), compressedSignBit_neg (by decide) (by decide)]
    have hlsb : decide ((Secp256k1.n - 1) % 2 = 1) = false := by decide
    simp [P₀, w₀, wₐ, ha0, θ, compressedXBits_one_zero, compressedSignBit_one, boolToInt, hlsb]
  · have hlsb : decide (Secp256k1.lam % 2 = 1) = false := by decide
    simp [P₀, θ, compressedXBits_lam_zero, compressedSignBit_lam, boolToInt, hlsb]
  · rw [compressedXBits_neg (by decide) (by decide), compressedSignBit_neg (by decide) (by decide)]
    have hlsb : decide ((Secp256k1.n - Secp256k1.lam) % 2 = 1) = true := by decide
    simp [P₀, w₀, wₐ, ha0, θ, compressedXBits_lam_zero, compressedSignBit_lam, boolToInt, hlsb]

end RhoFloor.PTFFloor
