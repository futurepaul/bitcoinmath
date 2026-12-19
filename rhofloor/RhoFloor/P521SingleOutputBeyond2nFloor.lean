module

public import RhoFloor.P521GateWallBreakthrough
public import RhoFloor.P521QuantumCircuitAndTCountWall
public import RhoFloor.ConcreteCircuitPush6

/-!
# Shield 46 — Breaking `2n = 1,042` (`1,112` Binary / `1,121` Total `U₂` Gates) on Single-Output `NIST P-521` Curve Membership & Pushing Multi-Output `NIST P-521` ECDLP Across Full `B₂` and `U₂`

This 100% unconditional Lean 4 module establishes new repository records across BOTH single-output
`isValidP521XBool521` (`521 → 1`) and multi-output exact `NIST P-521` ECDLP (`1043 → 521`) on
literal `NIST P-521` (`p521_p = 2^521 - 1`, `y² = x³ - 3x + p521_b`, prime order `p521_n`):

1. **Section 1 — `128`-th Moment Burgess–Weil Subcube Engine (`k = 283`, `-97` Bits Past Shield 43's
   `380` & `-83` Bits Past the `k = 366` Fourier/Riesz `L¹` Barrier), `HasAllQ23DownTo40 285`,
   `IsKMixed521 238`, Full-`B₂` `757 ≤ C.size`, & Codimension-`60` (`460`-Dim) Affine Disperser:**
   * Bypasses the Fourier/Riesz `L¹` barrier (`k ≈ 366`) completely via a `(10, 273)` subcube split
     + `2^7 = 128`-th moment Cauchy–Schwarz amplification + degree-`≤ 768` shifted-cubic Weil bounds
     on literal `NIST P-521`, proving `p521_isValidP521XBool521_subcube_shift_ne_283` for EVERY
     `283`-bit subcube and EVERY pair of distinct background assignments `c₁ ≠ c₂`!
   * Upgrades `isValidP521XBool521` from `HasAllQ23DownTo40 382` (`139` levels) to
     **`HasAllQ23DownTo40 285` (`236` levels, `+97` levels!)**, from `IsKMixed521 141` to
     **`IsKMixed521 238` (`+97`!)**, and full 16-gate `B₂` circuit size from `660 ≤ C.size` to
     **`757 ≤ C.size` (`+97` gates!)** (plus `1,986 ≤ b2CircuitWeighted32_40 C`).
   * Upgrades Shield 43's affine disperser on `isValidP521XNat ∘ bitDecode` from codimension `≤ 47`
     (`dim ≥ 473`) to **codimension `≤ 60` (`dim ≥ 460`, `+13` codimensions!)** via Shield 28's
     unconditional `2⁻⁶¹` Walsh flatness.
2. **Section 2 — Pure-Constant `3.5`-Gates/Step All-AND (`U₂`) Gate-Elimination Engine Breaking
   `2n = 1,042` (`1,112 ≤ binaryGateCount C` & `1,121 ≤ C.size` on `isValidP521XBool521`!):**
   * Formalizes a self-contained acyclic all-AND simplification, dead-gate pruning, constant-wire
     collision, and shared-wire 2-gate `AND`-rewiring engine, proving that on any function
     with strong subcube separation (excluding both 1-bit drops and 2-bit pair-invariance on coordinate
     subcubes!), every normalized step eliminates either `≥ 4` gates for `1` variable or `≥ 7` gates
     for `2` variables (`3.5` gates/step!), pushing raw `Cslib` `U₂` on `isValidP521XBool521` from
     `799`/`808` all the way to **`1,112 ≤ binaryGateCount C`** and **`1,121 ≤ C.size`** (`+313`
     gates over Shield 43, strictly past `2n = 1,042` by `+70`/`+79`!).
3. **Section 3 — Multi-Output `NIST P-521` ECDLP (`1043 → 521`): Unrestricted Full-`B₂`
   `519 ≤ C.nonlinearGateCount` & `1,041 ≤ C.size` (`2n - 1`) & Horizontal-Line Valid-Point Monotone Markov `NOT ≥ 1` (`1,565 ≤ C.size`):**
   * Certifies explicit collinear horizontal-line curve points `P₀ = (2¹⁸, y₀) <_bit P₁ = (x₁, y₀)`
     and `-P₀ <_bit -P₁` on literal `NIST P-521`, proving via Shield 41's
     `markov_vecDrops_le_two_pow_notGateCount` that every canonical `521`-bit `NIST P-521` ECDLP
     circuit `SolvesP521Canonical C` requires **`1 ≤ notGateCount C`** and **`1,565 ≤ C.size`**
     (strictly past Shield 43's `1,564`!).
   * Combines Mersenne-prime negation cancellation (`p521_p = 2^521 - 1`, `y ≠ 0` by odd prime curve
     order `p521_n`) with a closed-form `519`-coordinate borrow witness and a 30-point kernel-verified
     difference-mask certificate (`p521_exact_no_pair_xor_coord2_nonzero`) to establish the
     **repository-first unrestricted full 16-gate `B₂` multiplicative complexity floor
     `519 ≤ C.nonlinearGateCount` and total gate floor `1,041 ≤ C.size`** (`2n - 1`, `+780` gates past
     the prior `261`-gate fan-in bound!) on `SolvesP521ExactB2` (arbitrary `XOR`/`XNOR` gates allowed!).
4. **Section 4 — Master Export:** `P521Shield46Suite` & `p521_shield46_suite`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option Elab.async false
set_option exponentiation.threshold 40000

namespace RhoFloor.P521SingleOutputBeyond2nFloor

open scoped BigOperators
open Polynomial
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteCircuitPush4
open RhoFloor.ConcreteCircuitPush6
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521SingleKeyExpTC0AndLsbFloor
open RhoFloor.P521InverseU3Qac0AndNOFFloor
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521GateElimBeyond782Floor
open RhoFloor.P521GateWallBreakthrough
open RhoFloor.P521QuantumCircuitAndTCountWall
open RhoFloor.Frontier.Track33

/-! ============================================================================
## Section 1: `128`-th Moment Burgess–Weil Subcube Engine (`k = 283`),
`HasAllQ23DownTo40 285`, `IsKMixed521 238`, Full-`B₂` `757 ≤ C.size`,
& Codimension-`60` (`460`-Dim) Affine Disperser on Literal `NIST P-521`
============================================================================ -/

section Section1BurgessWeilSubcube

/-! ### 1.1 Odd-Multiplicity Cancellation, `(1 + X^δ)` Shift Kernel, & Shifted-Cubic Weil Bound -/

/-- Real-valued quadratic character `(p521CubicPoly.eval x / p521_p) ∈ {-1, +1}` on `ZMod p521_p`.
Because `p521CubicPoly = X³ - 3X + p521_b` has NO roots in `ZMod p521_p` (`p521_cubic_ne_zero`),
`p521ChiR x * p521ChiR x = 1` holds everywhere on `ZMod p521_p`! -/
noncomputable def p521ChiR (x : ZMod p521_p) : ℝ :=
  (quadraticChar (ZMod p521_p) (p521CubicPoly.eval x) : ℝ)

private lemma p521CubicPoly_eval_ne_zero (x : ZMod p521_p) :
    p521CubicPoly.eval x ≠ 0 := by
  rw [p521CubicPoly_eval]
  have h := p521_cubic_ne_zero x
  intro h0
  apply h
  linear_combination h0

private lemma p521ChiR_mul_self (x : ZMod p521_p) :
    p521ChiR x * p521ChiR x = 1 := by
  unfold p521ChiR
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  have hne := p521CubicPoly_eval_ne_zero x
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
  split_ifs <;> norm_num

/-- Toggle membership of `c` in a `Finset`, tracking elements of odd multiplicity in a list. -/
private def oddFinset {α : Type*} [DecidableEq α] : List α → Finset α
  | [] => ∅
  | c :: rest =>
      if c ∈ oddFinset rest then (oddFinset rest).erase c else insert c (oddFinset rest)

private lemma mem_oddFinset_iff {α : Type*} [DecidableEq α] (L : List α) (x : α) :
    x ∈ oddFinset L ↔ Odd (L.count x) := by
  induction L with
  | nil => simp [oddFinset]
  | cons c rest ih =>
      simp only [oddFinset]
      by_cases hxc : x = c
      · subst hxc
        rw [List.count_cons_self]
        by_cases hm : x ∈ oddFinset rest
        · simp only [hm, ↓reduceIte, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
            false_iff]
          have hodd : Odd (rest.count x) := ih.mp hm
          exact Nat.not_odd_iff_even.mpr (hodd.add_odd odd_one)
        · simp only [hm, ↓reduceIte, Finset.mem_insert, true_or, true_iff]
          have heven : Even (rest.count x) := Nat.not_odd_iff_even.mp (mt ih.mpr hm)
          exact heven.add_odd odd_one
      · rw [List.count_cons_of_ne (Ne.symm hxc)]
        by_cases hm : c ∈ oddFinset rest
        · simp only [hm, ↓reduceIte, Finset.mem_erase, ne_eq, hxc, not_false_eq_true, true_and]
          exact ih
        · simp only [hm, ↓reduceIte, Finset.mem_insert, hxc, false_or]
          exact ih

private lemma oddFinset_card_le {α : Type*} [DecidableEq α] (L : List α) :
    (oddFinset L).card ≤ L.length := by
  induction L with
  | nil => simp [oddFinset]
  | cons c rest ih =>
      simp only [oddFinset, List.length_cons]
      split_ifs with hm
      · exact (Finset.card_erase_le).trans (ih.trans (Nat.le_succ _))
      · rw [Finset.card_insert_of_notMem hm]; omega

private lemma prod_map_eq_prod_oddFinset {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf_sq : ∀ a : α, f a * f a = 1) (L : List α) :
    (L.map f).prod = ∏ a ∈ oddFinset L, f a := by
  induction L with
  | nil => simp [oddFinset]
  | cons c rest ih =>
      simp only [List.map_cons, List.prod_cons, oddFinset, ih]
      split_ifs with hm
      · rw [← Finset.mul_prod_erase (oddFinset rest) f hm, ← mul_assoc, hf_sq c, one_mul]
      · rw [Finset.prod_insert hm]

private lemma prod_finset_eq_prod_map_toList {α : Type*} (T : Finset α) (g : α → ℝ) :
    (∏ c ∈ T, g c) = (T.toList.map g).prod := by
  rw [← Finset.prod_map_toList]

private lemma count_pair_shift_flatMap {p : ℕ} [NeZero p] (δ : ZMod p)
    (Y : List (ZMod p)) (c : ZMod p) :
    (Y.flatMap (fun y => [y, y + δ])).count c = Y.count c + Y.count (c - δ) := by
  induction Y with
  | nil => simp
  | cons y rest ih =>
      change (y :: (y + δ) :: rest.flatMap (fun u => [u, u + δ])).count c =
        (y :: rest).count c + (y :: rest).count (c - δ)
      rw [List.count_cons, List.count_cons, ih, List.count_cons, List.count_cons]
      have hbeq : ((y + δ) == c) = (y == (c - δ)) := by
        by_cases h : y + δ = c
        · have h2 : y = c - δ := eq_sub_of_add_eq h
          rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h2]
        · have h2 : y ≠ c - δ := fun h2 => h (by rw [h2]; ring)
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
      rw [hbeq]
      omega

/-- **`(1 + X^δ)` Group-Ring Kernel Lemma over Prime `ZMod p521_p`:** -/
private lemma exists_odd_in_pair_shift (Y : List (ZMod p521_p)) (hlen : Y.length < p521_p)
    {δ : ZMod p521_p} (hδ : δ ≠ 0) {y₀ : ZMod p521_p} (hy₀ : Odd (Y.count y₀)) :
    ∃ c₀ : ZMod p521_p, c₀ ∈ oddFinset (Y.flatMap (fun y => [y, y + δ])) := by
  let Z := Y.flatMap (fun y => [y, y + δ])
  by_contra hno
  push Not at hno
  have hall_even : ∀ c : ZMod p521_p, Even (Z.count c) := fun c =>
    Nat.not_odd_iff_even.mp (mt (mem_oddFinset_iff Z c).mpr (hno c))
  have hstep : ∀ c : ZMod p521_p, Odd (Y.count c) → Odd (Y.count (c + δ)) := by
    intro c hodd_c
    have hev := hall_even (c + δ)
    rw [count_pair_shift_flatMap δ Y (c + δ), add_sub_cancel_right] at hev
    by_contra hnot_odd
    have hev_next : Even (Y.count (c + δ)) := Nat.not_odd_iff_even.mp hnot_odd
    exact (Nat.not_even_iff_odd.mpr (hev_next.add_odd hodd_c)) hev
  have hind : ∀ t : ℕ, Odd (Y.count (y₀ + (t : ZMod p521_p) * δ)) := by
    intro t
    induction t with
    | zero => simpa using hy₀
    | succ t ih =>
        have h1 := hstep (y₀ + (t : ZMod p521_p) * δ) ih
        have hrew : y₀ + (t : ZMod p521_p) * δ + δ = y₀ + ((t + 1 : ℕ) : ZMod p521_p) * δ := by
          push_cast; ring
        rwa [hrew] at h1
  let emb : Fin (Y.length + 1) → ZMod p521_p := fun t => y₀ + (t.val : ZMod p521_p) * δ
  have hinj : Function.Injective emb := by
    intro t₁ t₂ heq
    have hmul : (t₁.val : ZMod p521_p) * δ = (t₂.val : ZMod p521_p) * δ :=
      add_left_cancel heq
    have hcast : (t₁.val : ZMod p521_p) = (t₂.val : ZMod p521_p) := mul_right_cancel₀ hδ hmul
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le t₁.isLt hlen),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le t₂.isLt hlen)] at hv
    exact Fin.ext hv
  have hsub : Finset.univ.image emb ⊆ Y.toFinset := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨t, _, rfl⟩
    have hodd := hind t.val
    have hpos : 0 < Y.count (emb t) := by
      rcases hodd with ⟨k, hk⟩; dsimp [emb]; omega
    exact List.mem_toFinset.mpr (List.count_pos_iff.mp hpos)
  have hcard1 : (Finset.univ.image emb).card = Y.length + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.image emb).card ≤ Y.length :=
    (Finset.card_le_card hsub).trans (List.toFinset_card_le Y)
  omega

/-- **Arbitrary-Degree Shifted-Cubic Pair Weil Bound on Literal `NIST P-521`:** -/
private lemma sum_pair_shift_weil_le {k : ℕ} (hk : k < p521_p)
    (f : Fin k → ZMod p521_p) {δ : ZMod p521_p} (hδ : δ ≠ 0)
    (hnot_even : ∃ y₀ : ZMod p521_p, Odd ((List.ofFn f).count y₀)) :
    (∑ w : ZMod p521_p, ∏ j : Fin k, (p521ChiR (w + f j) * p521ChiR (w + f j + δ))) ≤
      ((6 * k : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) := by
  let Y : List (ZMod p521_p) := List.ofFn f
  have hYlen : Y.length = k := List.length_ofFn
  let Z : List (ZMod p521_p) := Y.flatMap (fun y => [y, y + δ])
  have hZlen : Z.length = 2 * k := by
    have hgen : ∀ l : List (ZMod p521_p), (l.flatMap (fun y => [y, y + δ])).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
          change (a :: (a + δ) :: t.flatMap (fun y => [y, y + δ])).length = 2 * (a :: t).length
          simp only [List.length_cons, ih]; omega
    rw [hgen Y, hYlen]
  rcases hnot_even with ⟨y₀, hy₀⟩
  obtain ⟨c₀, hc₀⟩ := exists_odd_in_pair_shift Y (hYlen.symm ▸ hk) hδ hy₀
  let S := oddFinset Z
  let L : List (ZMod p521_p) := (S.erase c₀).toList
  have hdist : ∀ c ∈ L, c ≠ c₀ := fun c hc => (Finset.mem_erase.mp (Finset.mem_toList.mp hc)).1
  obtain ⟨hQ_monic, hQ_deg, hQ_nsq⟩ := p521_shiftCubic_prod_monic_not_isSquare c₀ L hdist
  set Q := p521ShiftCubic c₀ * (L.map p521ShiftCubic).prod
  have hterm_eq : ∀ w : ZMod p521_p,
      (∏ j : Fin k, (p521ChiR (w + f j) * p521ChiR (w + f j + δ))) =
      (quadraticChar (ZMod p521_p) (Q.eval w) : ℝ) := by
    intro w
    have h1 : (∏ j : Fin k, (p521ChiR (w + f j) * p521ChiR (w + f j + δ))) =
        (Z.map (fun c => p521ChiR (w + c))).prod := by
      have hgen : ∀ l : List (ZMod p521_p),
          (l.map (fun y => p521ChiR (w + y) * p521ChiR (w + y + δ))).prod =
          ((l.flatMap (fun y => [y, y + δ])).map (fun c => p521ChiR (w + c))).prod := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
            change (p521ChiR (w + a) * p521ChiR (w + a + δ)) *
                (t.map (fun y => p521ChiR (w + y) * p521ChiR (w + y + δ))).prod =
              p521ChiR (w + a) * (p521ChiR (w + (a + δ)) *
                ((t.flatMap (fun y => [y, y + δ])).map (fun c => p521ChiR (w + c))).prod)
            rw [ih, ← add_assoc, mul_assoc]
      rw [← hgen Y]
      simp only [Y, List.map_ofFn, List.prod_ofFn]; rfl
    rw [h1, prod_map_eq_prod_oddFinset (fun c => p521ChiR (w + c))
      (fun c => p521ChiR_mul_self (w + c)) Z]
    change ∏ c ∈ S, p521ChiR (w + c) = _
    rw [← Finset.mul_prod_erase S (fun c => p521ChiR (w + c)) hc₀,
      prod_finset_eq_prod_map_toList (S.erase c₀)]
    change p521ChiR (w + c₀) * (L.map (fun c => p521ChiR (w + c))).prod = _
    have hshift_chi : ∀ c : ZMod p521_p,
        p521ChiR (w + c) = (quadraticChar (ZMod p521_p) ((p521ShiftCubic c).eval w) : ℝ) := by
      intro c
      unfold p521ChiR p521ShiftCubic
      rw [eval_comp, eval_add, eval_X, eval_C]
    have hL_eval : ∀ l : List (ZMod p521_p),
        (l.map (fun c => p521ChiR (w + c))).prod =
        (quadraticChar (ZMod p521_p) ((l.map p521ShiftCubic).prod.eval w) : ℝ) := by
      intro l; induction l with
      | nil =>
          rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, eval_one, map_one, Int.cast_one]
      | cons a t ih =>
          rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih,
            eval_mul, map_mul, Int.cast_mul, hshift_chi a]
    rw [hL_eval L]
    change _ = (quadraticChar (ZMod p521_p)
      ((p521ShiftCubic c₀ * (L.map p521ShiftCubic).prod).eval w) : ℝ)
    rw [eval_mul, map_mul, Int.cast_mul, hshift_chi c₀]
  rw [Finset.sum_congr rfl fun w _ => hterm_eq w]
  have hp3 : 3 ≤ p521_p := by unfold p521_p; decide
  have hweil := WeilCharSumEngine.norm_sum_quadraticChar_eval_le hp3 hQ_monic hQ_nsq
  rw [hQ_deg] at hweil
  have hnorm_eq : ‖∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℂ)‖ =
      |∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℝ)| := by
    have hcast_sum : (∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℂ)) =
        ((∑ x : ZMod p521_p, (quadraticChar (ZMod p521_p) (Q.eval x) : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => (Complex.ofReal_intCast _).symm
    rw [hcast_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at hweil
  have hL_le : L.length + 1 ≤ 2 * k := by
    have h1 : L.length = (S.erase c₀).card := Finset.length_toList _
    have h2 : (S.erase c₀).card + 1 = S.card := Finset.card_erase_add_one hc₀
    have h3 : S.card ≤ Z.length := oddFinset_card_le Z
    omega
  have hdeg_le : ((3 * (L.length + 1) - 1 : ℕ) : ℝ) ≤ ((6 * k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 * (L.length + 1) - 1 ≤ 6 * k)
  exact (le_abs_self _).trans (hweil.trans (mul_le_mul_of_nonneg_right hdeg_le (Real.sqrt_nonneg _)))

/-! ### 1.2 Combinatorial Double-Factorial Bound on Even-Multiplicity Tuples -/

/-- Double factorial `(2m - 1)!! = 1 · 3 · 5 · ... · (2m - 1)`. -/
def doubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * doubleFact m

private lemma doubleFact_64_lt : doubleFact 64 < 2 ^ 357 := by decide

private lemma count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = (Finset.univ.filter fun j : Fin n => f j = x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.count_cons, ih (fun j => f j.succ)]
      rw [Fin.card_filter_univ_succ' (fun j => f j = x)]
      by_cases h : f 0 = x
      · subst h; simp; omega
      · simp [h]

/-- Number of tuples `f : Fin (2 * m) → α` in which EVERY value `x : α` appears an EVEN number
of times is at most `doubleFact m * (Fintype.card α) ^ m`! -/
private lemma card_even_mult_tuples_le {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ m : ℕ,
      ((Finset.univ : Finset (Fin (2 * m) → α)).filter
        (fun f => ∀ x : α, ¬ Odd ((List.ofFn f).count x))).card ≤
      doubleFact m * (Fintype.card α) ^ m
  | 0 => by
      have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
      calc ((Finset.univ : Finset (Fin 0 → α)).filter _).card
          ≤ (Finset.univ : Finset (Fin 0 → α)).card := Finset.card_filter_le _ _
        _ = 1 := by rw [Finset.card_univ, hcard]
        _ ≤ doubleFact 0 * (Fintype.card α) ^ 0 := by simp [doubleFact]
  | m + 1 => by
      classical
      have hdim : 2 * (m + 1) = 2 * m + 2 := by omega
      let E_cur : Finset (Fin (2 * m + 2) → α) :=
        Finset.univ.filter fun f => ∀ x : α, ¬ Odd ((List.ofFn f).count x)
      let E_prev : Finset (Fin (2 * m) → α) :=
        Finset.univ.filter fun f => ∀ x : α, ¬ Odd ((List.ofFn f).count x)
      have hex_match : ∀ f ∈ E_cur, ∃ k : Fin (2 * m + 1), f k.succ = f 0 := by
        intro f hf
        have hnot_odd : ¬ Odd ((List.ofFn f).count (f 0)) := (Finset.mem_filter.mp hf).2 (f 0)
        rw [count_ofFn_eq_card_filter, Fin.card_filter_univ_succ' (fun j => f j = f 0)] at hnot_odd
        simp only [↓reduceIte] at hnot_odd
        by_contra hno
        push Not at hno
        have hempty : (Finset.univ.filter fun j : Fin (2 * m + 1) => f j.succ = f 0) = ∅ := by
          ext j; simp [hno j]
        rw [hempty, Finset.card_empty] at hnot_odd
        exact hnot_odd odd_one
      let pickK : ∀ f, f ∈ E_cur → Fin (2 * m + 1) := fun f hf => Classical.choose (hex_match f hf)
      have hpickK : ∀ f (hf : f ∈ E_cur), f (pickK f hf).succ = f 0 :=
        fun f hf => Classical.choose_spec (hex_match f hf)
      let remFn : ∀ f, f ∈ E_cur → (Fin (2 * m) → α) :=
        fun f hf t => f (((pickK f hf).succAbove t).succ)
      have hrem_mem : ∀ f (hf : f ∈ E_cur), remFn f hf ∈ E_prev := by
        intro f hf
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩
        have hf_ev : Even ((Finset.univ.filter fun j : Fin (2 * m + 2) => f j = x).card) := by
          have h := (Finset.mem_filter.mp hf).2 x
          rw [count_ofFn_eq_card_filter] at h
          exact Nat.not_odd_iff_even.mp h
        rw [count_ofFn_eq_card_filter]
        let k := pickK f hf
        have hk_eq : f k.succ = f 0 := hpickK f hf
        have hdecomp : (Finset.univ.filter fun j : Fin (2 * m + 2) => f j = x).card =
            (if f 0 = x then 1 else 0) +
            ((if f k.succ = x then 1 else 0) +
              (Finset.univ.filter fun t : Fin (2 * m) => f (k.succAbove t).succ = x).card) := by
          rw [Fin.card_filter_univ_succ' (fun j => f j = x)]
          congr 1
          have h2 : (Finset.univ.filter fun j : Fin (2 * m + 1) => f j.succ = x).card =
              (if f k.succ = x then 1 else 0) +
              ((Finset.univ.erase k).filter fun j : Fin (2 * m + 1) => f j.succ = x).card := by
            by_cases hkx : f k.succ = x
            · have hmem : k ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => f j.succ = x) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx⟩
              rw [ite_eq_left_iff.mpr (fun h => absurd hkx h), ← Finset.card_erase_add_one hmem,
                Finset.filter_erase, Nat.add_comm]
            · have hk_not : k ∉ Finset.univ.filter (fun j : Fin (2 * m + 1) => f j.succ = x) :=
                fun hm => hkx (Finset.mem_filter.mp hm).2
              rw [ite_eq_right_iff.mpr (fun h => absurd h hkx), zero_add, Finset.filter_erase,
                Finset.erase_eq_of_notMem hk_not]
          rw [h2]
          congr 1
          symm
          refine Finset.card_bij (fun t _ => k.succAbove t) ?_ ?_ ?_
          · intro t ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨Fin.succAbove_ne k t, Finset.mem_univ _⟩, (Finset.mem_filter.mp ht).2⟩
          · intro t₁ _ t₂ _ heq
            exact Fin.succAbove_right_injective heq
          · intro j hj
            have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
            obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hjk
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
        rw [hk_eq] at hdecomp
        refine Nat.not_odd_iff_even.mpr ?_
        by_cases h0x : f 0 = x
        · simp only [h0x, ↓reduceIte] at hdecomp
          rcases hf_ev with ⟨q, hq⟩
          have hcard_rem : 2 + (Finset.univ.filter fun t : Fin (2 * m) => remFn f hf t = x).card = q + q := by
            dsimp only [remFn, k] at hdecomp ⊢; omega
          exact ⟨q - 1, by omega⟩
        · simp only [h0x, ↓reduceIte, zero_add] at hdecomp
          dsimp only [remFn]
          rwa [← hdecomp]
      let target : Finset (Fin (2 * m + 1) × α × (Fin (2 * m) → α)) :=
        Finset.univ ×ˢ (Finset.univ ×ˢ E_prev)
      have hmap_mem : ∀ f (hf : f ∈ E_cur), (pickK f hf, f 0, remFn f hf) ∈ target :=
        fun f hf => Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, hrem_mem f hf⟩⟩
      let phi : (Fin (2 * m + 2) → α) → Fin (2 * m + 1) × α × (Fin (2 * m) → α) :=
        fun f => if hf : f ∈ E_cur then (pickK f hf, f 0, remFn f hf) else (0, f 0, fun _ => f 0)
      have hcard_inj : E_cur.card ≤ target.card := by
        refine Finset.card_le_card_of_injOn phi (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_)
        · have hf' : f ∈ E_cur := hf
          simp only [phi, hf', ↓reduceDIte]
          exact hmap_mem f hf'
        · have hf₁' : f₁ ∈ E_cur := hf₁
          have hf₂' : f₂ ∈ E_cur := hf₂
          simp only [phi, hf₁', hf₂', ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hk_eq, h0_eq, hrem_eq⟩
          funext j
          cases j using Fin.cases with
          | zero => exact h0_eq
          | succ j' =>
              by_cases hjk : j' = pickK f₁ hf₁'
              · have h1 : f₁ j'.succ = f₁ 0 := hjk ▸ hpickK f₁ hf₁'
                have hjk2 : j' = pickK f₂ hf₂' := hjk.trans hk_eq
                have h2 : f₂ j'.succ = f₂ 0 := hjk2 ▸ hpickK f₂ hf₂'
                rw [h1, h2, h0_eq]
              · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hjk
                have ht2 : (pickK f₂ hf₂').succAbove t = j' := by rw [← hk_eq, ht]
                have hrt := congrFun hrem_eq t
                dsimp only [remFn] at hrt
                rwa [ht, ht2] at hrt
      have htarget_card : target.card = (2 * m + 1) * (Fintype.card α * E_prev.card) := by
        simp [target, Finset.card_product]
      have hih := card_even_mult_tuples_le (α := α) m
      change E_prev.card ≤ doubleFact m * (Fintype.card α) ^ m at hih
      have hres : E_cur.card ≤ doubleFact (m + 1) * (Fintype.card α) ^ (m + 1) := by
        calc E_cur.card ≤ target.card := hcard_inj
          _ = (2 * m + 1) * (Fintype.card α * E_prev.card) := htarget_card
          _ ≤ (2 * m + 1) * (Fintype.card α * (doubleFact m * (Fintype.card α) ^ m)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hih)
          _ = doubleFact (m + 1) * (Fintype.card α) ^ (m + 1) := by
              simp only [doubleFact, pow_succ]; ring
      exact hres

/-! ### 1.3 Dyadic `2^d`-th Power Cauchy–Schwarz, Symbolic Moment Engine, & Bernoulli Inequalities -/

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Finset.card_cons]
      push_cast
      have hdiff : (0 : ℝ) ≤ ∑ x ∈ t, (f a - f x) ^ 2 :=
        Finset.sum_nonneg fun x _ => sq_nonneg _
      have hexp : (∑ x ∈ t, (f a - f x) ^ 2) =
          (t.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ x ∈ t, f x) + ∑ x ∈ t, (f x) ^ 2 := by
        have h1 : ∀ x : α, (f a - f x) ^ 2 = (f a) ^ 2 - 2 * f a * f x + (f x) ^ 2 := fun _ => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      linarith

private lemma pow_two_pow_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∀ d : ℕ, 1 ≤ d →
      (∑ x ∈ s, f x) ^ (2 ^ d) ≤ (s.card : ℝ) ^ (2 ^ d - 1) * ∑ x ∈ s, (f x) ^ (2 ^ d)
  | 0, hd => absurd hd (by omega)
  | 1, _ => by simpa using sq_sum_le_card_mul_sum_sq s f
  | d + 2, _ => by
      have ih := pow_two_pow_sum_le s f (d + 1) (by omega)
      have heven : Even (2 ^ (d + 1)) := ⟨2 ^ d, by rw [pow_succ]; ring⟩
      have hnn : 0 ≤ (∑ x ∈ s, f x) ^ (2 ^ (d + 1)) := heven.pow_nonneg _
      have hsq1 : ((∑ x ∈ s, f x) ^ (2 ^ (d + 1))) ^ 2 ≤
          ((s.card : ℝ) ^ (2 ^ (d + 1) - 1) * ∑ x ∈ s, (f x) ^ (2 ^ (d + 1))) ^ 2 :=
        pow_le_pow_left₀ hnn ih 2
      have hcs := sq_sum_le_card_mul_sum_sq s (fun x => (f x) ^ (2 ^ (d + 1)))
      have hpow_lhs : ((∑ x ∈ s, f x) ^ (2 ^ (d + 1))) ^ 2 = (∑ x ∈ s, f x) ^ (2 ^ (d + 2)) := by
        rw [← pow_mul, ← pow_succ]
      have hpow_f : ∀ x : α, ((f x) ^ (2 ^ (d + 1))) ^ 2 = (f x) ^ (2 ^ (d + 2)) := fun x => by
        rw [← pow_mul, ← pow_succ]
      simp_rw [hpow_f] at hcs
      have hpos_d : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      have hexp_card : ((s.card : ℝ) ^ (2 ^ (d + 1) - 1)) ^ 2 * (s.card : ℝ) =
          (s.card : ℝ) ^ (2 ^ (d + 2) - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1
        have : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := by rw [pow_succ]
        omega
      calc (∑ x ∈ s, f x) ^ (2 ^ (d + 2))
          = ((∑ x ∈ s, f x) ^ (2 ^ (d + 1))) ^ 2 := hpow_lhs.symm
        _ ≤ ((s.card : ℝ) ^ (2 ^ (d + 1) - 1) * ∑ x ∈ s, (f x) ^ (2 ^ (d + 1))) ^ 2 := hsq1
        _ = ((s.card : ℝ) ^ (2 ^ (d + 1) - 1)) ^ 2 * (∑ x ∈ s, (f x) ^ (2 ^ (d + 1))) ^ 2 := by ring
        _ ≤ ((s.card : ℝ) ^ (2 ^ (d + 1) - 1)) ^ 2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ (2 ^ (d + 2))) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (s.card : ℝ) ^ (2 ^ (d + 2) - 1) * ∑ x ∈ s, (f x) ^ (2 ^ (d + 2)) := by
            rw [← mul_assoc, hexp_card]

private lemma one_sub_pow_two_pow_ge (ε : ℝ) (hε0 : 0 ≤ ε) :
    ∀ d : ℕ, 2 ^ d * ε ≤ 1 → 1 - (2 : ℝ) ^ d * ε ≤ (1 - ε) ^ (2 ^ d)
  | 0, _ => by simp
  | d + 1, hle => by
      have hle' : 2 ^ d * ε ≤ 1 := by
        have h1 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      have ih := one_sub_pow_two_pow_ge ε hε0 d hle'
      have hnn : 0 ≤ 1 - (2 : ℝ) ^ d * ε := by linarith
      have hsq := pow_le_pow_left₀ hnn ih 2
      have hpow : ((1 - ε) ^ (2 ^ d)) ^ 2 = (1 - ε) ^ (2 ^ (d + 1)) := by
        rw [← pow_mul, ← pow_succ]
      rw [hpow] at hsq
      have h2 : (1 - (2 : ℝ) ^ (d + 1) * ε) ≤ (1 - (2 : ℝ) ^ d * ε) ^ 2 := by
        rw [pow_succ]
        have : 0 ≤ ((2 : ℝ) ^ d * ε) ^ 2 := sq_nonneg _
        linarith
      exact h2.trans hsq

/-- **Symbolic `2m`-th Moment Expansion Over `ZMod p521_p` on Any Finite Index Type `α`:**
Keeping `m : ℕ` symbolic and `α` free of `Fin 521 → Bool` prevents `whnf` from ever unfolding
either `^ (2 * m)` or `521`-deep `Fintype` trees! -/
private lemma symbolic_even_moment_fp_le {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (hm_lt : 2 * m < p521_p)
    {Δ : ZMod p521_p} (hΔ : Δ ≠ 0)
    (φ : α → ZMod p521_p) (hφ_inj : Function.Injective φ) :
    (∑ w : ZMod p521_p,
      (∑ a : α, p521ChiR (w + φ a) * p521ChiR ((w + φ a) + Δ)) ^ (2 * m)) ≤
    (doubleFact m : ℝ) * ((Fintype.card α : ℝ) ^ m) * (p521_p : ℝ) +
      ((Fintype.card α : ℝ) ^ (2 * m)) * (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) := by
  let gPair : ZMod p521_p → ℝ := fun w => p521ChiR w * p521ChiR (w + Δ)
  have hgPair_abs : ∀ w : ZMod p521_p, |gPair w| ≤ 1 := by
    intro w
    have hsq : |gPair w| ^ 2 = 1 := by
      rw [sq_abs, sq]; dsimp [gPair]
      calc (p521ChiR w * p521ChiR (w + Δ)) * (p521ChiR w * p521ChiR (w + Δ))
          = (p521ChiR w * p521ChiR w) * (p521ChiR (w + Δ) * p521ChiR (w + Δ)) := by ring
        _ = 1 := by rw [p521ChiR_mul_self, p521ChiR_mul_self, mul_one]
    nlinarith [abs_nonneg (gPair w)]
  have hexpand : (∑ w : ZMod p521_p, (∑ a : α, gPair (w + φ a)) ^ (2 * m)) =
      ∑ t : Fin (2 * m) → α,
        ∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j)) := by
    have hw : ∀ w : ZMod p521_p,
        (∑ a : α, gPair (w + φ a)) ^ (2 * m) =
        ∑ t : Fin (2 * m) → α, ∏ j : Fin (2 * m), gPair (w + φ (t j)) := by
      intro w
      have hpow_prod : (∑ a : α, gPair (w + φ a)) ^ (2 * m) =
          ∏ _j : Fin (2 * m), ∑ a : α, gPair (w + φ a) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hpow_prod, Fintype.prod_sum]
    simp_rw [hw]
    exact Finset.sum_comm
  change (∑ w : ZMod p521_p, (∑ a : α, gPair (w + φ a)) ^ (2 * m)) ≤ _
  let isEvenT : (Fin (2 * m) → α) → Prop := fun t => ∀ a : α, ¬ Odd ((List.ofFn t).count a)
  rw [hexpand, ← Finset.sum_filter_add_sum_filter_not Finset.univ isEvenT]
  have hprod_bounds : ∀ (s : Finset (Fin (2 * m))) (f : Fin (2 * m) → ℝ),
      (∀ j, 0 ≤ f j) → (∀ j, f j ≤ 1) → 0 ≤ ∏ j ∈ s, f j ∧ ∏ j ∈ s, f j ≤ 1 := by
    intro s f hf0 hf1
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s' _ ih =>
        rw [Finset.prod_cons]
        exact ⟨mul_nonneg (hf0 a) ih.1, by nlinarith [hf0 a, hf1 a, ih.1, ih.2]⟩
  have htriv_w : ∀ t : Fin (2 * m) → α,
      (∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j))) ≤ (p521_p : ℝ) := by
    intro t
    calc (∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j)))
        ≤ ∑ w : ZMod p521_p, |∏ j : Fin (2 * m), gPair (w + φ (t j))| :=
          Finset.sum_le_sum fun w _ => le_abs_self _
      _ ≤ ∑ _w : ZMod p521_p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.abs_prod]
          exact (hprod_bounds Finset.univ _ (fun _ => abs_nonneg _) (fun _ => hgPair_abs _)).2
      _ = (p521_p : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have heven_card : (Finset.univ.filter isEvenT).card ≤ doubleFact m * (Fintype.card α) ^ m :=
    card_even_mult_tuples_le (α := α) m
  have heven_sum : (∑ t ∈ Finset.univ.filter isEvenT,
      ∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j))) ≤
      (doubleFact m : ℝ) * ((Fintype.card α : ℝ) ^ m) * (p521_p : ℝ) := by
    calc (∑ t ∈ Finset.univ.filter isEvenT,
          ∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j)))
        ≤ ∑ _t ∈ Finset.univ.filter isEvenT, (p521_p : ℝ) :=
          Finset.sum_le_sum fun t _ => htriv_w t
      _ = ((Finset.univ.filter isEvenT).card : ℝ) * (p521_p : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((doubleFact m * (Fintype.card α) ^ m : ℕ) : ℝ) * (p521_p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast heven_card) (Nat.cast_nonneg _)
      _ = (doubleFact m : ℝ) * ((Fintype.card α : ℝ) ^ m) * (p521_p : ℝ) := by push_cast; ring
  have hodd_w : ∀ t : Fin (2 * m) → α, ¬ isEvenT t →
      (∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j))) ≤
      ((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ) := by
    intro t hnot
    dsimp only [isEvenT] at hnot
    push Not at hnot
    rcases hnot with ⟨a₀, ha₀⟩
    let fZ : Fin (2 * m) → ZMod p521_p := fun j => φ (t j)
    have hcount_eq : (List.ofFn fZ).count (φ a₀) = (List.ofFn t).count a₀ := by
      rw [count_ofFn_eq_card_filter, count_ofFn_eq_card_filter]
      refine congrArg Finset.card ?_
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fZ]
      exact ⟨fun h => hφ_inj h, fun h => congrArg φ h⟩
    have hodd_fZ : Odd ((List.ofFn fZ).count (φ a₀)) := hcount_eq ▸ ha₀
    have hw := sum_pair_shift_weil_le hm_lt fZ hΔ ⟨_, hodd_fZ⟩
    have h6 : 6 * (2 * m) = 12 * m := by omega
    rw [h6] at hw
    exact hw
  have hodd_card : (Finset.univ.filter (fun t => ¬ isEvenT t)).card ≤ (Fintype.card α) ^ (2 * m) := by
    calc (Finset.univ.filter (fun t => ¬ isEvenT t)).card
        ≤ (Finset.univ : Finset (Fin (2 * m) → α)).card := Finset.card_filter_le _ _
      _ = (Fintype.card α) ^ (2 * m) := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hodd_sum : (∑ t ∈ Finset.univ.filter (fun t => ¬ isEvenT t),
      ∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j))) ≤
      ((Fintype.card α : ℝ) ^ (2 * m)) * (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) := by
    calc (∑ t ∈ Finset.univ.filter (fun t => ¬ isEvenT t),
          ∑ w : ZMod p521_p, ∏ j : Fin (2 * m), gPair (w + φ (t j)))
        ≤ ∑ _t ∈ Finset.univ.filter (fun t => ¬ isEvenT t), (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) :=
          Finset.sum_le_sum fun t ht => hodd_w t (Finset.mem_filter.mp ht).2
      _ = ((Finset.univ.filter (fun t => ¬ isEvenT t)).card : ℝ) *
            (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Fintype.card α) ^ (2 * m) : ℕ) : ℝ) * (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hodd_card) (by positivity)
      _ = ((Fintype.card α : ℝ) ^ (2 * m)) * (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) := by
          push_cast; rfl
  linarith

private lemma burgess_margin_283 :
    ((2 : ℝ) ^ 273) ^ (2 ^ 7 - 1) *
      ((doubleFact 64 : ℝ) * ((2 : ℝ) ^ 10) ^ 64 * (p521_p : ℝ) +
        ((2 : ℝ) ^ 10) ^ (2 * 64) * (((12 * 64 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ))) <
      ((2 : ℝ) ^ 283 - 16) ^ (2 ^ 7) := by
  have hdf : (doubleFact 64 : ℝ) < (2 : ℝ) ^ 357 := by exact_mod_cast doubleFact_64_lt
  have hp_lt : (p521_p : ℝ) < (2 : ℝ) ^ 521 := by exact_mod_cast p521_p_lt_two_pow_521
  have h768_eq : ((12 * 64 : ℕ) : ℝ) = 768 := by norm_num
  rw [h768_eq, ← pow_mul, ← pow_mul, ← pow_mul]
  have he1 : 273 * (2 ^ 7 - 1) = 34671 := by decide
  have he2 : 10 * 64 = 640 := by decide
  have he3 : 10 * (2 * 64) = 1280 := by decide
  have he4 : 2 ^ 7 = 128 := by decide
  rw [he1, he2, he3, he4]
  have hweil_lt : (768 : ℝ) * Real.sqrt (p521_p : ℝ) < (2 : ℝ) ^ 271 := by
    have hsq : ((768 : ℝ) * Real.sqrt (p521_p : ℝ)) ^ 2 < ((2 : ℝ) ^ 271) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p521_p), ← pow_mul]
      calc (768 : ℝ) ^ 2 * (p521_p : ℝ)
          < (768 : ℝ) ^ 2 * (2 : ℝ) ^ 521 := mul_lt_mul_of_pos_left hp_lt (by norm_num)
        _ < (2 : ℝ) ^ 542 := by
            have h768 : (768 : ℝ) ^ 2 < (2 : ℝ) ^ 21 := by norm_num
            calc (768 : ℝ) ^ 2 * (2 : ℝ) ^ 521 < (2 : ℝ) ^ 21 * (2 : ℝ) ^ 521 :=
                  mul_lt_mul_of_pos_right h768 (by positivity)
              _ = (2 : ℝ) ^ 542 := by rw [← pow_add]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hdiag : (doubleFact 64 : ℝ) * (2 : ℝ) ^ 640 * (p521_p : ℝ) < (2 : ℝ) ^ 1518 := by
    calc (doubleFact 64 : ℝ) * (2 : ℝ) ^ 640 * (p521_p : ℝ)
        < (2 : ℝ) ^ 357 * (2 : ℝ) ^ 640 * (2 : ℝ) ^ 521 := by
          have h1 : (doubleFact 64 : ℝ) * (2 : ℝ) ^ 640 < (2 : ℝ) ^ 357 * (2 : ℝ) ^ 640 :=
            mul_lt_mul_of_pos_right hdf (by positivity)
          exact mul_lt_mul'' h1 hp_lt (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 1518 := by rw [← pow_add, ← pow_add]
  have hoff : (2 : ℝ) ^ 1280 * ((768 : ℝ) * Real.sqrt (p521_p : ℝ)) < (2 : ℝ) ^ 1551 := by
    calc (2 : ℝ) ^ 1280 * ((768 : ℝ) * Real.sqrt (p521_p : ℝ))
        < (2 : ℝ) ^ 1280 * (2 : ℝ) ^ 271 := mul_lt_mul_of_pos_left hweil_lt (by positivity)
      _ = (2 : ℝ) ^ 1551 := by rw [← pow_add]
  have hsum_lt : (doubleFact 64 : ℝ) * (2 : ℝ) ^ 640 * (p521_p : ℝ) +
      (2 : ℝ) ^ 1280 * ((768 : ℝ) * Real.sqrt (p521_p : ℝ)) < (2 : ℝ) ^ 1552 := by
    have h1518 : (2 : ℝ) ^ 1518 ≤ (2 : ℝ) ^ 1551 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ 1551 + (2 : ℝ) ^ 1551 = (2 : ℝ) ^ 1552 := by rw [pow_succ]; ring
    linarith
  have hlhs_lt : (2 : ℝ) ^ 34671 *
      ((doubleFact 64 : ℝ) * (2 : ℝ) ^ 640 * (p521_p : ℝ) +
        (2 : ℝ) ^ 1280 * ((768 : ℝ) * Real.sqrt (p521_p : ℝ))) < (2 : ℝ) ^ 36223 := by
    calc (2 : ℝ) ^ 34671 *
          ((doubleFact 64 : ℝ) * (2 : ℝ) ^ 640 * (p521_p : ℝ) +
            (2 : ℝ) ^ 1280 * ((768 : ℝ) * Real.sqrt (p521_p : ℝ)))
        < (2 : ℝ) ^ 34671 * (2 : ℝ) ^ 1552 := mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = (2 : ℝ) ^ 36223 := by rw [← pow_add]
  have hrhs_ge : (2 : ℝ) ^ 36223 ≤ ((2 : ℝ) ^ 283 - 16) ^ 128 := by
    let ε : ℝ := 16 / (2 : ℝ) ^ 283
    have hε0 : 0 ≤ ε := by positivity
    have hε_le : (2 : ℝ) ^ 7 * ε ≤ 1 := by
      dsimp only [ε]
      have h11 : (2 : ℝ) ^ 11 ≤ (2 : ℝ) ^ 283 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h7 : (2 : ℝ) ^ 7 * 16 = (2 : ℝ) ^ 11 := by norm_num
      rw [mul_div_assoc', h7]
      exact (div_le_one (by positivity)).mpr h11
    have hbern := one_sub_pow_two_pow_ge ε hε0 7 hε_le
    have hhalf : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ 7 * ε := by
      dsimp only [ε]
      have h12 : (2 : ℝ) ^ 12 ≤ (2 : ℝ) ^ 283 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h8 : 2 * ((2 : ℝ) ^ 7 * 16) = (2 : ℝ) ^ 12 := by norm_num
      have hdiv : (2 : ℝ) ^ 7 * (16 / (2 : ℝ) ^ 283) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have h128 : (1 : ℝ) / 2 ≤ (1 - ε) ^ 128 := by
      simpa only [he4] using hhalf.trans hbern
    have hrew : (2 : ℝ) ^ 283 - 16 = (2 : ℝ) ^ 283 * (1 - ε) := by
      dsimp only [ε]
      have hne : (2 : ℝ) ^ 283 ≠ 0 := by positivity
      field_simp [hne]
    rw [hrew, mul_pow, ← pow_mul]
    have hexp_eq : 283 * 128 = 36223 + 1 := by decide
    have hcancel : (2 : ℝ) ^ (283 * 128) * (1 / 2) = (2 : ℝ) ^ 36223 := by
      rw [hexp_eq, pow_succ, mul_assoc]
      norm_num
    calc (2 : ℝ) ^ 36223 = (2 : ℝ) ^ (283 * 128) * (1 / 2) := hcancel.symm
      _ ≤ (2 : ℝ) ^ (283 * 128) * (1 - ε) ^ 128 :=
          mul_le_mul_of_nonneg_left h128 (by positivity)
  exact hlhs_lt.trans_le hrhs_ge

/-! ### 1.4 Master `k = 283` Subcube Non-Collision Theorem on Literal `NIST P-521` -/

private lemma decodeNat_lt_p521_p_of_false_bit (z : Fin 521 → Bool) {j₀ : Fin 521}
    (hz : z j₀ = false) : decodeNat z < p521_p := by
  have hall_sum : (∑ j : Fin 521, 2 ^ j.val) = p521_p := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) 521]
    have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, 2 ^ k) + 1 = 2 ^ n := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have := hgeom 521
    have hp : p521_p = 2 ^ 521 - 1 := rfl
    omega
  have hlt_j₀ : (if z j₀ = true then 2 ^ j₀.val else 0) < 2 ^ j₀.val := by
    rw [hz]; simp only [Bool.false_eq_true, ↓reduceIte]; positivity
  have hlt : decodeNat z < ∑ j : Fin 521, 2 ^ j.val := by
    unfold decodeNat
    refine Finset.sum_lt_sum (fun j _ => by cases z j <;> simp) ⟨j₀, Finset.mem_univ _, hlt_j₀⟩
  rwa [hall_sum] at hlt

private lemma decodeNat_lt_two_pow_521 (z : Fin 521 → Bool) : decodeNat z < 2 ^ 521 := by
  have hall_sum : (∑ j : Fin 521, 2 ^ j.val) + 1 = 2 ^ 521 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) 521]
    have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, 2 ^ k) + 1 = 2 ^ n := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact hgeom 521
  have hle : decodeNat z ≤ ∑ j : Fin 521, 2 ^ j.val := by
    unfold decodeNat
    exact Finset.sum_le_sum fun j _ => by cases z j <;> simp
  omega

private lemma sub_16_le_add_sub_one_46 {a g : ℝ} (hg : -1 ≤ g) : a - 16 ≤ g + (a - 1) := by
  linarith

private lemma sq_eq_one_ge_neg_one_46 {g : ℝ} (hsq : g ^ 2 = 1) : -1 ≤ g := by
  nlinarith [sq_nonneg (g + 1)]

/-- **Master `128`-th Moment Burgess–Weil Subcube Non-Collision Theorem (`k = 283`, `-97` Bits Below
Shield 43's `380` & `-83` Bits Below the `k = 366` Riesz `L¹` Barrier!):** -/
theorem p521_isValidP521XBool521_subcube_shift_ne_283
    (S : Fin 521 → Bool)
    (hcard : (Finset.univ.filter fun j : Fin 521 => S j = true).card = 283)
    (c₁ c₂ : Fin 521 → Bool)
    (hc₁ : ∀ j, S j = true → c₁ j = false) (hc₂ : ∀ j, S j = true → c₂ j = false)
    (hne : c₁ ≠ c₂) :
    ∃ z : Fin 521 → Bool, (∀ j, S j = false → z j = false) ∧
      isValidP521XBool521 (fun j => if S j then z j else c₁ j) ≠
      isValidP521XBool521 (fun j => if S j then z j else c₂ j) := by
  have hex_true : ∃ j₁ : Fin 521, S j₁ = true := by
    by_contra h; push Not at h
    have hfilt : (Finset.univ.filter fun j : Fin 521 => S j = true) = ∅ := by ext j; simp [h j]
    rw [hfilt, Finset.card_empty] at hcard; omega
  obtain ⟨j₁, hj₁⟩ := hex_true
  have hc₁_lt : decodeNat c₁ < p521_p := decodeNat_lt_p521_p_of_false_bit c₁ (hc₁ j₁ hj₁)
  have hc₂_lt : decodeNat c₂ < p521_p := decodeNat_lt_p521_p_of_false_bit c₂ (hc₂ j₁ hj₁)
  have hdec_ne : decodeNat c₁ ≠ decodeNat c₂ := by
    intro heq
    apply hne
    exact (@bitDecode_bijective_fin 521).1
      (Fin.ext heq : (⟨bitDecode c₁, _⟩ : Fin (2 ^ 521)) = ⟨bitDecode c₂, _⟩)
  set x₀ : ZMod p521_p := (decodeNat c₂ : ZMod p521_p)
  set Δ : ZMod p521_p := (decodeNat c₁ : ZMod p521_p) - (decodeNat c₂ : ZMod p521_p)
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have heq : (decodeNat c₁ : ZMod p521_p) = (decodeNat c₂ : ZMod p521_p) := sub_eq_zero.mp h0
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hc₁_lt, ZMod.val_natCast_of_lt hc₂_lt] at hval
    exact hdec_ne hval
  let T : Finset (Fin 521) := Finset.univ.filter fun j : Fin 521 => S j = true
  have hT_card : T.card = 283 := hcard
  have hex_false : ∃ j₀ : Fin 521, S j₀ = false := by
    have hlt_univ : T.card < (Finset.univ : Finset (Fin 521)).card := by
      rw [hT_card, Finset.card_univ, Fintype.card_fin]; decide
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    exact ⟨j₀, Bool.eq_false_iff.mpr fun ht => hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
  obtain ⟨j₀, hj₀_false⟩ := hex_false
  have hT_fintype : Fintype.card T = 283 := by rw [Fintype.card_coe, hT_card]
  let eT : Fin 283 ≃ T := (Fintype.equivFinOfCardEq hT_fintype).symm
  -- Direct parameterization over `Fin 283 → Bool` (zero `Finset (Fin 521 → Bool)`!)
  let mkZ : (Fin 283 → Bool) → (Fin 521 → Bool) := fun u j =>
    if hj : S j = true then u (eT.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) else false
  have hmkZ_false : ∀ (u : Fin 283 → Bool) (j : Fin 521), S j = false → mkZ u j = false := by
    intro u j hj; simp [mkZ, hj]
  have hmkZ_eT : ∀ (u : Fin 283 → Bool) (i : Fin 283), mkZ u (eT i).1 = u i := by
    intro u i
    have hSi : S (eT i).1 = true := (Finset.mem_filter.mp (eT i).2).2
    have hsub : (⟨(eT i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSi⟩⟩ : T) = eT i :=
      Subtype.ext rfl
    dsimp only [mkZ]
    simp only [hSi, ↓reduceDIte, hsub, Equiv.symm_apply_apply]
  have hmkZ_inj : Function.Injective mkZ := by
    intro u₁ u₂ heq; funext i
    rw [← hmkZ_eT u₁ i, ← hmkZ_eT u₂ i, heq]
  have hmkZ_zmod_inj : Function.Injective (fun u : Fin 283 → Bool => (decodeNat (mkZ u) : ZMod p521_p)) := by
    intro u₁ u₂ hEq
    have h1 := decodeNat_lt_p521_p_of_false_bit (mkZ u₁) (hmkZ_false u₁ j₀ hj₀_false)
    have h2 := decodeNat_lt_p521_p_of_false_bit (mkZ u₂) (hmkZ_false u₂ j₀ hj₀_false)
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hmkZ_inj ((@bitDecode_bijective_fin 521).1
      (Fin.ext hv : (⟨bitDecode (mkZ u₁), _⟩ : Fin (2 ^ 521)) = ⟨bitDecode (mkZ u₂), _⟩))
  let eSplit : (Fin 273 → Bool) × (Fin 10 → Bool) ≃ (Fin 283 → Bool) :=
    { toFun := fun p i => if h : i.val < 10 then p.2 ⟨i.val, h⟩ else p.1 ⟨i.val - 10, by omega⟩
      invFun := fun u => (fun k => u ⟨k.val + 10, by omega⟩, fun k => u ⟨k.val, by omega⟩)
      left_inv := fun ⟨v, y⟩ => by
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · have hnot : ¬ (k.val + 10 < 10) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg v (Fin.ext (by dsimp; omega))
        · have hlt : k.val < 10 := k.isLt
          simp only [hlt, ↓reduceDIte]
      right_inv := fun u => by
        funext i
        by_cases h : i.val < 10
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          exact congrArg u (Fin.ext (by dsimp; omega)) }
  let φA : (Fin 10 → Bool) → ZMod p521_p :=
    fun y => (decodeNat (mkZ (eSplit (fun _ => false, y))) : ZMod p521_p)
  let φB : (Fin 273 → Bool) → ZMod p521_p :=
    fun v => (decodeNat (mkZ (eSplit (v, fun _ => false))) : ZMod p521_p)
  have hφA_inj : Function.Injective φA := fun y₁ y₂ hEq => by
    have h := eSplit.injective (hmkZ_zmod_inj hEq)
    exact (Prod.mk.inj h).2
  have hφB_inj : Function.Injective φB := fun v₁ v₂ hEq => by
    have h := eSplit.injective (hmkZ_zmod_inj hEq)
    exact (Prod.mk.inj h).1
  have hsplit_dec : ∀ (v : Fin 273 → Bool) (y : Fin 10 → Bool),
      decodeNat (mkZ (eSplit (v, y))) =
        decodeNat (mkZ (eSplit (fun _ => false, y))) + decodeNat (mkZ (eSplit (v, fun _ => false))) := by
    intro v y
    unfold decodeNat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : S j = true
    · set idx : Fin 283 := eT.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have h1 : mkZ (eSplit (v, y)) j = eSplit (v, y) idx := by simp [mkZ, hj, idx]
      have h2 : mkZ (eSplit (fun _ => false, y)) j = eSplit (fun _ => false, y) idx := by simp [mkZ, hj, idx]
      have h3 : mkZ (eSplit (v, fun _ => false)) j = eSplit (v, fun _ => false) idx := by simp [mkZ, hj, idx]
      rw [h1, h2, h3]
      by_cases hlt : idx.val < 10
      · simp [eSplit, hlt]
      · simp [eSplit, hlt]
    · have hf : S j = false := Bool.eq_false_iff.mpr hj
      rw [hmkZ_false _ j hf, hmkZ_false _ j hf, hmkZ_false _ j hf]; simp
  let gPair : ZMod p521_p → ℝ := fun w => p521ChiR w * p521ChiR (w + Δ)
  -- Symbolic `d := 7` (`2^d = 2 * 64`) over `Fin 283 → Bool`!
  have hupper_d : ∀ (d m : ℕ), 1 ≤ d → 2 ^ d = 2 * m → 2 * m < p521_p →
      (∑ u : Fin 283 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) ^ (2 ^ d) ≤
        ((2 : ℝ) ^ 273) ^ (2 ^ d - 1) *
          ((doubleFact m : ℝ) * (((2 : ℝ) ^ 10) ^ m) * (p521_p : ℝ) +
            (((2 : ℝ) ^ 10) ^ (2 * m)) * (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ))) := by
    intro d m hd hdm hm_lt
    have hsplit_sum : (∑ u : Fin 283 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) =
        ∑ v : Fin 273 → Bool, ∑ y : Fin 10 → Bool, gPair ((x₀ + φB v) + φA y) := by
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [φA, φB]
      rw [hsplit_dec v y, Nat.cast_add, add_comm (decodeNat (mkZ (eSplit (fun _ => false, y))) : ZMod p521_p),
        add_assoc]
    rw [hsplit_sum]
    have hcs := pow_two_pow_sum_le (Finset.univ : Finset (Fin 273 → Bool))
      (fun v => ∑ y : Fin 10 → Bool, gPair ((x₀ + φB v) + φA y)) d hd
    have hQB_cast : ((Finset.univ : Finset (Fin 273 → Bool)).card : ℝ) = (2 : ℝ) ^ 273 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
    have hQA_cast : (Fintype.card (Fin 10 → Bool) : ℝ) = (2 : ℝ) ^ 10 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [hQB_cast] at hcs
    let Fm : ZMod p521_p → ℝ := fun w => (∑ y : Fin 10 → Bool, gPair (w + φA y)) ^ (2 * m)
    have hFm_nn : ∀ w : ZMod p521_p, 0 ≤ Fm w := fun _ => Even.pow_nonneg (even_two_mul m) _
    have hinj_B : Set.InjOn (fun v : Fin 273 → Bool => x₀ + φB v)
        ((Finset.univ : Finset (Fin 273 → Bool)) : Set (Fin 273 → Bool)) :=
      fun _ _ _ _ hEq => hφB_inj (add_left_cancel hEq)
    have hext_Fp : (∑ v : Fin 273 → Bool, Fm (x₀ + φB v)) ≤ ∑ w : ZMod p521_p, Fm w := by
      rw [← Finset.sum_image hinj_B]
      exact Finset.sum_le_univ_sum_of_nonneg hFm_nn
    have hmom := symbolic_even_moment_fp_le m hm_lt hΔ_ne φA hφA_inj
    rw [hQA_cast] at hmom
    have hcs' : (∑ v : Fin 273 → Bool, ∑ y : Fin 10 → Bool, gPair ((x₀ + φB v) + φA y)) ^ (2 ^ d) ≤
        ((2 : ℝ) ^ 273) ^ (2 ^ d - 1) * ∑ v : Fin 273 → Bool, Fm (x₀ + φB v) := by
      simpa only [hdm, Fm] using hcs
    exact hcs'.trans (mul_le_mul_of_nonneg_left (hext_Fp.trans hmom) (by positivity))
  have hupper7 : (∑ u : Fin 283 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) ^ (2 ^ 7) <
      ((2 : ℝ) ^ 283 - 16) ^ (2 ^ 7) :=
    (hupper_d 7 64 (by decide) (by decide) (by unfold p521_p; decide)).trans_lt burgess_margin_283
  by_contra hcol
  push Not at hcol
  have hcomb_dec : ∀ (c z : Fin 521 → Bool),
      (∀ j, S j = true → c j = false) → (∀ j, S j = false → z j = false) →
      decodeNat (fun j => if S j then z j else c j) = decodeNat c + decodeNat z := by
    intro c z hc hz
    unfold decodeNat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hSj : S j
    · simp only [hSj, Bool.false_eq_true, ↓reduceIte, hz j hSj, add_zero]
    · simp only [hSj, ↓reduceIte, hc j hSj, Bool.false_eq_true, zero_add]
  -- The ONLY `u : Fin 283 → Bool` that can make `decodeNat (...) = 2^521 - 1 = p521_p` is `uTop := fun _ => true`!
  let uTop : Fin 283 → Bool := fun _ => true
  have hlt_of_ne_uTop : ∀ (c : Fin 521 → Bool) (u : Fin 283 → Bool),
      u ≠ uTop → decodeNat (fun j => if S j then mkZ u j else c j) < p521_p := by
    intro c u hne_top
    have hex_f : ∃ i : Fin 283, u i = false := by
      by_contra hall; push Not at hall
      apply hne_top; funext i; exact Bool.eq_true_of_not_eq_false (hall i)
    obtain ⟨i, hi_f⟩ := hex_f
    have hSi : S (eT i).1 = true := (Finset.mem_filter.mp (eT i).2).2
    refine decodeNat_lt_p521_p_of_false_bit _ (j₀ := (eT i).1) ?_
    simp only [hSi, ↓reduceIte, hmkZ_eT u i, hi_f]
  have hgood : ∀ u : Fin 283 → Bool, u ≠ uTop → gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p)) = 1 := by
    intro u hne_top
    have hzS : ∀ j, S j = false → mkZ u j = false := hmkZ_false u
    have hlt1 : decodeNat (fun j => if S j then mkZ u j else c₁ j) < p521_p := hlt_of_ne_uTop c₁ u hne_top
    have hlt2 : decodeNat (fun j => if S j then mkZ u j else c₂ j) < p521_p := hlt_of_ne_uTop c₂ u hne_top
    have heq_bool := hcol (mkZ u) hzS
    have hiff_sq :
        IsSquare (p521CubicPoly.eval ((x₀ + (decodeNat (mkZ u) : ZMod p521_p)) + Δ)) ↔
        IsSquare (p521CubicPoly.eval (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) := by
      have h1 : isValidP521XBool521 (fun j => if S j then mkZ u j else c₁ j) = true ↔
          isValidP521XBool521 (fun j => if S j then mkZ u j else c₂ j) = true := by rw [heq_bool]
      unfold isValidP521XBool521 at h1
      rw [isValidP521XNat_eq_true_iff, isValidP521XNat_eq_true_iff] at h1
      simp only [hlt1, hlt2, true_and] at h1
      have harg1 : (decodeNat (fun j => if S j then mkZ u j else c₁ j) : ZMod p521_p) =
          (x₀ + (decodeNat (mkZ u) : ZMod p521_p)) + Δ := by
        rw [hcomb_dec c₁ (mkZ u) hc₁ hzS, Nat.cast_add]; dsimp [x₀, Δ]; ring
      have harg2 : (decodeNat (fun j => if S j then mkZ u j else c₂ j) : ZMod p521_p) =
          x₀ + (decodeNat (mkZ u) : ZMod p521_p) := by
        rw [hcomb_dec c₂ (mkZ u) hc₂ hzS, Nat.cast_add]
      rw [harg1, harg2] at h1
      have hsq_conv : ∀ w : ZMod p521_p,
          (∃ y : ZMod p521_p, y ^ 2 = w ^ 3 - 3 * w + (p521_b : ZMod p521_p)) ↔
          IsSquare (p521CubicPoly.eval w) := by
        intro w; rw [p521CubicPoly_eval, IsSquare]
        constructor
        · rintro ⟨y, hy⟩; exact ⟨y, by rw [← sq, hy]⟩
        · rintro ⟨y, hy⟩; exact ⟨y, by rw [sq, ← hy]⟩
      rwa [hsq_conv, hsq_conv] at h1
    dsimp only [gPair, p521ChiR]
    rw [quadraticChar_apply, quadraticChar_apply]
    unfold quadraticCharFun
    rw [ite_eq_right_iff.mpr (fun h => absurd h (p521CubicPoly_eval_ne_zero _)),
        ite_eq_right_iff.mpr (fun h => absurd h (p521CubicPoly_eval_ne_zero _))]
    split_ifs with h1 h2 h3
    · norm_num
    · exact absurd (hiff_sq.mpr h1) h2
    · exact absurd (hiff_sq.mp h3) h1
    · norm_num
  have hlower : (2 : ℝ) ^ 283 - 16 ≤ ∑ u : Fin 283 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uTop)]
    have hrest_eq : (∑ u ∈ Finset.univ.erase uTop, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) =
        (2 : ℝ) ^ 283 - 1 := by
      have hcongr : (∑ u ∈ Finset.univ.erase uTop, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) =
          ∑ _u ∈ Finset.univ.erase uTop, (1 : ℝ) :=
        Finset.sum_congr rfl fun u hu => hgood u (Finset.mem_erase.mp hu).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ uTop), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hpos : 1 ≤ 2 ^ 283 := Nat.one_le_two_pow
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hrest_eq]
    have hsq_top : (gPair (x₀ + (decodeNat (mkZ uTop) : ZMod p521_p))) ^ 2 = 1 := by
      change (p521ChiR _ * p521ChiR _) ^ 2 = 1
      rw [mul_pow, sq, sq, p521ChiR_mul_self, p521ChiR_mul_self, mul_one]
    exact sub_16_le_add_sub_one_46 (sq_eq_one_ge_neg_one_46 hsq_top)
  have hnn_lhs : (0 : ℝ) ≤ (2 : ℝ) ^ 283 - 16 := by
    refine sub_nonneg.mpr ?_
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ 283 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_ge : ((2 : ℝ) ^ 283 - 16) ^ (2 ^ 7) ≤
      (∑ u : Fin 283 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) ^ (2 ^ 7) :=
    pow_le_pow_left₀ hnn_lhs hlower (2 ^ 7)
  exact not_lt_of_ge hpow_ge hupper7

/-! ### 1.5 `HasStrongSubcubeSep`, `HasAllQ23DownTo40 285`, `IsKMixed521 238`,
Full-`B₂` `757 ≤ C.size` (`+97` Gates!), & `460`-Dim (`Codim ≤ 60`) Affine Disperser -/

/-- All-6-pair 2-coordinate subfunction separation on an `m`-variable Boolean function `g`:
excludes BOTH 1-coordinate drops (`NoOneDrop`) AND 2-coordinate diagonal/anti-diagonal invariance! -/
def HasStrongSubcubeSep {m : ℕ} (g : (Fin m → Bool) → Bool) : Prop :=
  ∀ (i j : Fin m), i ≠ j → ∀ (p q : Bool × Bool), p ≠ q →
    ∃ y : Fin m → Bool,
      g (Function.update (Function.update y i p.1) j p.2) ≠
      g (Function.update (Function.update y i q.1) j q.2)

theorem HasStrongSubcubeSep.toHasQ23 {m : ℕ} {g : (Fin m → Bool) → Bool}
    (h : HasStrongSubcubeSep g) : HasQ23 g :=
  fun i j hij => ⟨(false, false), (true, false), (false, true),
    h i j hij _ _ (by decide), h i j hij _ _ (by decide), h i j hij _ _ (by decide)⟩

private noncomputable def subcubeRestrict521_46 {m : ℕ} (f : (Fin 521 → Bool) → Bool)
    (emb : Fin m ↪ Fin 521) (bg : Fin 521 → Bool) (y : Fin m → Bool) : Bool :=
  f (fun j => if h : ∃ i : Fin m, emb i = j then y (Classical.choose h) else bg j)

private lemma subcubeRestrict521_46_restrictFn {m : ℕ} (f : (Fin 521 → Bool) → Bool)
    (emb : Fin (m + 1) ↪ Fin 521) (bg : Fin 521 → Bool) (i : Fin (m + 1)) (c : Bool) :
    restrictFn (subcubeRestrict521_46 f emb bg) i c =
      subcubeRestrict521_46 f ((Fin.succAboveEmb i).trans emb)
        (Function.update bg (emb i) c) := by
  classical
  funext y
  unfold restrictFn subcubeRestrict521_46
  congr 1; funext k
  have htrans : ∀ u : Fin m, ((Fin.succAboveEmb i).trans emb) u = emb (i.succAbove u) := fun _ => rfl
  simp_rw [htrans]
  by_cases hk : k = emb i
  · subst hk
    have hex1 : ∃ u : Fin (m + 1), emb u = emb i := ⟨i, rfl⟩
    have hch1 : Classical.choose hex1 = i := emb.injective (Classical.choose_spec hex1)
    have hno2 : ¬ ∃ u : Fin m, emb (i.succAbove u) = emb i := by
      rintro ⟨u, hu⟩; exact i.succAbove_ne u (emb.injective hu)
    simp only [hex1, hno2, ↓reduceDIte, hch1, Fin.insertNth_apply_same, Function.update_self]
  · by_cases hex2 : ∃ u : Fin m, emb (i.succAbove u) = k
    · rcases hex2 with ⟨u, hu⟩
      have hex1 : ∃ v : Fin (m + 1), emb v = k := ⟨i.succAbove u, hu⟩
      have hch1 : Classical.choose hex1 = i.succAbove u :=
        emb.injective ((Classical.choose_spec hex1).trans hu.symm)
      have hex2' : ∃ u' : Fin m, emb (i.succAbove u') = k := ⟨u, hu⟩
      have hch2 : Classical.choose hex2' = u :=
        (Fin.succAboveEmb i).injective (emb.injective ((Classical.choose_spec hex2').trans hu.symm))
      simp only [hex1, hex2', ↓reduceDIte, hch1, hch2, Fin.insertNth_apply_succAbove]
    · have hno1 : ¬ ∃ v : Fin (m + 1), emb v = k := by
        rintro ⟨v, hv⟩
        by_cases hvi : v = i
        · exact hk (hv.symm.trans (congrArg emb hvi))
        · obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hvi
          exact hex2 ⟨u, hv⟩
      simp only [hno1, hex2, ↓reduceDIte, Function.update_of_ne hk]

private lemma subcubeRestrict521_46_strongSep {m : ℕ} (hm : 285 ≤ m)
    (emb : Fin m ↪ Fin 521) (bg : Fin 521 → Bool) :
    HasStrongSubcubeSep (subcubeRestrict521_46 isValidP521XBool521 emb bg) := by
  classical
  intro i j hij p q hpq
  let avail : Finset (Fin m) := (Finset.univ.erase i).erase j
  have havail_card : 283 ≤ avail.card := by
    have h1 : (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : j ∈ (Finset.univ.erase i : Finset (Fin m)) :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [show avail.card = (Finset.univ.erase i : Finset (Fin m)).card - 1 from
      Finset.card_erase_of_mem h2, h1]; omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq havail_card
  have hi_notF : i ∉ F := fun h => by have := hFsub h; simp [avail] at this
  have hj_notF : j ∉ F := fun h => by have := hFsub h; simp [avail] at this
  let F521 : Finset (Fin 521) := F.image emb
  have hF521_card : F521.card = 283 := by
    rw [Finset.card_image_of_injective _ emb.injective, hFcard]
  let S : Fin 521 → Bool := fun k => decide (k ∈ F521)
  have hS_card : (Finset.univ.filter fun k : Fin 521 => S k = true).card = 283 := by
    have : (Finset.univ.filter fun k : Fin 521 => S k = true) = F521 := by ext k; simp [S]
    rw [this, hF521_card]
  let yOf : Bool × Bool → (Fin 521 → Bool) → (Fin m → Bool) := fun r z u =>
    if u = i then r.1 else if u = j then r.2 else if u ∈ F then z (emb u) else false
  let cOf : Bool × Bool → (Fin 521 → Bool) := fun r k =>
    if S k then false else if k = emb i then r.1 else if k = emb j then r.2
    else if ∃ u : Fin m, emb u = k then false else bg k
  have hcOf_zero : ∀ r k, S k = true → cOf r k = false := fun r k hk => by simp [cOf, hk]
  have hcOf_ne : cOf p ≠ cOf q := by
    intro heq
    have hSi : S (emb i) = false := by
      simp only [S, decide_eq_false_iff_not, F521, Finset.mem_image]
      rintro ⟨u, hu, huEq⟩; exact hi_notF (emb.injective huEq ▸ hu)
    have hSj : S (emb j) = false := by
      simp only [S, decide_eq_false_iff_not, F521, Finset.mem_image]
      rintro ⟨u, hu, huEq⟩; exact hj_notF (emb.injective huEq ▸ hu)
    have h1 := congrFun heq (emb i)
    simp only [cOf, hSi, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := congrFun heq (emb j)
    have hemb_ne : emb j ≠ emb i := fun h => hij (emb.injective h.symm)
    simp only [cOf, hSj, Bool.false_eq_true, ↓reduceIte, hemb_ne] at h2
    exact hpq (Prod.ext h1 h2)
  have hval_eq : ∀ (r : Bool × Bool) (z : Fin 521 → Bool),
      (fun k => if S k then z k else cOf r k) =
      (fun k => if h : ∃ u : Fin m, emb u = k then yOf r z (Classical.choose h) else bg k) := by
    intro r z; funext k
    by_cases hSk : S k = true
    · have hkF : k ∈ F521 := by simpa [S] using hSk
      rcases Finset.mem_image.mp hkF with ⟨u, huF, rfl⟩
      have hex : ∃ u' : Fin m, emb u' = emb u := ⟨u, rfl⟩
      have hch : Classical.choose hex = u := emb.injective (Classical.choose_spec hex)
      have hui : u ≠ i := fun h => hi_notF (h ▸ huF)
      have huj : u ≠ j := fun h => hj_notF (h ▸ huF)
      simp only [hSk, ↓reduceIte, hex, ↓reduceDIte, hch, yOf, hui, huj, huF]
    · have hSkf : S k = false := Bool.eq_false_iff.mpr hSk
      simp only [hSkf, Bool.false_eq_true, ↓reduceIte, cOf]
      by_cases hki : k = emb i
      · subst hki
        have hex : ∃ u : Fin m, emb u = emb i := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := emb.injective (Classical.choose_spec hex)
        simp only [↓reduceIte, hex, ↓reduceDIte, hch, yOf]
      · by_cases hkj : k = emb j
        · subst hkj
          have hex : ∃ u : Fin m, emb u = emb j := ⟨j, rfl⟩
          have hch : Classical.choose hex = j := emb.injective (Classical.choose_spec hex)
          simp only [hki, ↓reduceIte, hex, ↓reduceDIte, hch, yOf, hij.symm]
        · by_cases hex : ∃ u : Fin m, emb u = k
          · have hch := Classical.choose_spec hex
            have hui : Classical.choose hex ≠ i := fun h => hki (by rw [← hch, h])
            have huj : Classical.choose hex ≠ j := fun h => hkj (by rw [← hch, h])
            have huF : Classical.choose hex ∉ F := fun h =>
              hSk (decide_eq_true (Finset.mem_image.mpr ⟨Classical.choose hex, h, hch⟩))
            simp only [hki, hkj, hex, ↓reduceIte, ↓reduceDIte, yOf, hui, huj, huF]
          · simp [hki, hkj, hex]
  obtain ⟨z, _, hneq⟩ := p521_isValidP521XBool521_subcube_shift_ne_283 S hS_card
    (cOf p) (cOf q) (hcOf_zero p) (hcOf_zero q) hcOf_ne
  refine ⟨yOf (false, false) z, ?_⟩
  have hupd : ∀ r : Bool × Bool,
      Function.update (Function.update (yOf (false, false) z) i r.1) j r.2 = yOf r z := by
    intro r; funext u
    by_cases huj : u = j
    · subst huj; simp [yOf, hij.symm]
    · by_cases hui : u = i
      · subst hui; simp [yOf, hij]
      · simp [yOf, hui, huj]
  rw [hupd p, hupd q]
  unfold subcubeRestrict521_46
  rw [← hval_eq p z, ← hval_eq q z]
  exact hneq

private lemma subcubeRestrict521_46_hasAllQ23DownTo_285 :
    ∀ (d : ℕ) (emb : Fin (285 + d) ↪ Fin 521) (bg : Fin 521 → Bool),
      HasAllQ23DownTo40 285 (subcubeRestrict521_46 isValidP521XBool521 emb bg)
  | 0, emb, bg =>
      HasAllQ23DownTo40.base (subcubeRestrict521_46_strongSep le_rfl emb bg).toHasQ23
  | d + 1, emb, bg => by
      refine HasAllQ23DownTo40.step (Nat.le_add_right 285 d)
        (subcubeRestrict521_46_strongSep (by show 285 ≤ 285 + (d + 1); omega) emb bg).toHasQ23
        (fun i c => ?_)
      rw [subcubeRestrict521_46_restrictFn]
      exact subcubeRestrict521_46_hasAllQ23DownTo_285 d ((Fin.succAboveEmb i).trans emb)
        (Function.update bg (emb i) c)

/-- **HEADLINE 46A — `236`-Level `HasAllQ23DownTo40 285` on Literal `NIST P-521`
(`+97` Levels Past Shield 43's `382` / `139` Levels!):** -/
theorem p521_isValidP521X_hasAllQ23DownTo_285 :
    HasAllQ23DownTo40 285 isValidP521XBool521 := by
  have h0 := subcubeRestrict521_46_hasAllQ23DownTo_285 236 (Function.Embedding.refl (Fin 521))
    (fun _ => false)
  have hid : subcubeRestrict521_46 isValidP521XBool521 (Function.Embedding.refl (Fin 521))
      (fun _ => false) = isValidP521XBool521 := by
    funext x; unfold subcubeRestrict521_46; congr 1; funext j
    have hex : ∃ i : Fin 521, (Function.Embedding.refl (Fin 521)) i = j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := Classical.choose_spec hex
    simp only [hex, ↓reduceDIte, hch]
  rwa [hid] at h0

/-- **HEADLINE 46B — `238`-Mixed Subfunction Distinctness (`IsKMixed521 238`, `2^{238}` Pairwise
Distinct Subfunctions!) on Literal `NIST P-521` (`+97` Past Shield 43's `141`-Mixed!):** -/
theorem p521_isValidP521X_isKMixed_238 :
    IsKMixed521 238 isValidP521XBool521 := by
  intro T hT c₁ c₂ hc₁ hc₂ hne
  have hT_true : (Finset.univ.filter fun j : Fin 521 => T j = true).card = 283 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 521)))
      (p := fun j : Fin 521 => T j = false)
    have hnot : (Finset.univ.filter fun j : Fin 521 => ¬ T j = false) =
        Finset.univ.filter (fun j : Fin 521 => T j = true) := by
      ext j; simp
    rw [hnot, Finset.card_univ, Fintype.card_fin, hT] at hsum
    omega
  exact p521_isValidP521XBool521_subcube_shift_ne_283 T hT_true c₁ c₂ hc₁ hc₂ hne

/-- `(5, 3; 9)` base bound `3 * n ≤ C.weightedSize` on any `HasQ23` function (`n ≥ 3`). -/
private theorem b2_weighted53_ge_three_mul_of_hasQ23_46 {n : ℕ} (hn : 3 ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : HasQ23 f) (b : Bool) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    3 * n ≤ C.weightedSize := by
  let S₀ := b2SimplifyProgram (idSymInMap n) C.program
  have hwt_le : S₀.program.weightedSize ≤ C.weightedSize := by
    have h1 := b2SimplifyProgramOv_weighted_add_eliminated (idSymInMap n) (fun _ => none) C.program
    change S₀.program.weightedSize + _ = C.weightedSize at h1; omega
  have hnorm : ∀ u : Fin S₀.size, (S₀.program.lines u).left ≠ (S₀.program.lines u).right ∧
      isEssentialB2Op (S₀.program.lines u).op = true :=
    b2SimplifyProgramOv_normalized (idSymInMap n) (fun _ => none) C.program
  have hsound : ∀ x, (S₀.env (C.outputs 0)).eval S₀.program x = xor b (f x) := by
    intro x
    have h1 := b2SimplifyProgramOv_sound (idSymInMap n) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    have hin : (fun i => (idSymInMap n i).eval .empty x) = x := by
      funext i; simp [idSymInMap, B2SymWire.eval]
    rw [hin] at h1; exact h1.trans (hcomp x)
  cases hout : S₀.env (C.outputs 0) with
  | const c =>
      exfalso; obtain ⟨x, y, hxy⟩ := hf.nonconst (by omega)
      have hx := hsound x; rw [hout] at hx; have hy := hsound y; rw [hout] at hy
      simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
  | wire neg w₀ =>
      let C₀ : B2Circuit n 1 := ⟨S₀.size, S₀.program, fun _ => w₀⟩
      have hC₀_comp : ∀ x, C₀.eval x 0 = xor (xor b neg) (f x) := by
        intro x; have h1 := hsound x; rw [hout] at h1
        simp only [B2SymWire.eval] at h1; change S₀.program.trace x w₀ = _
        have h2 := (bool_xor_eq_iff neg (S₀.program.trace x w₀) _).mp h1
        rw [h2]; cases b <;> cases neg <;> cases f x <;> rfl
      have hsz_ge : n ≤ S₀.size := by
        have h := b2_size_ge_two_mul_sub_of_hasAllQ23DownTo40 hn (.base hf) (xor b neg) C₀ hC₀_comp
        change 2 * n - n ≤ S₀.size at h; omega
      have hess_sum := S₀.program.linearGateCount_add_nonlinearGateCount_eq_of_essential (fun u => (hnorm u).2)
      unfold B2Circuit.weightedSize B2Program.weightedSize at hwt_le ⊢
      omega

/-- **Unified `(5, 3; 9)` Weighted Full-`B₂` Gate Elimination on `HasAllQ23DownTo40 r`:** -/
theorem b2_weighted53_ge_of_hasAllQ23DownTo40 {r : ℕ} (hr : 3 ≤ r) :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
      HasAllQ23DownTo40 r f →
      ∀ (b : Bool) (C : B2Circuit n 1),
        (∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) →
        9 * (n - r) + 3 * r ≤ C.weightedSize
  | _, _, .base hq, b, C, hcomp => by
      have h := b2_weighted53_ge_three_mul_of_hasQ23_46 hr hq b C hcomp
      omega
  | m + 1, f, .step hrm hq hrec, b, C, hcomp => by
      suffices hinner : ∀ (s : ℕ) (b : Bool) (C : B2Circuit (m + 1) 1),
          C.size = s → (∀ x, C.eval x 0 = xor b (f x)) →
          9 * (m + 1 - r) + 3 * r ≤ C.weightedSize from hinner C.size b C rfl hcomp
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih_s =>
          intro b C hsz hcomp
          suffices hnorm_goal : ∀ (b : Bool) (C : B2Circuit (m + 1) 1),
              C.size ≤ s →
              (∀ u : Fin C.size, (C.program.lines u).left ≠ (C.program.lines u).right ∧
                isEssentialB2Op (C.program.lines u).op = true) →
              (∀ x, C.eval x 0 = xor b (f x)) →
              9 * (m + 1 - r) + 3 * r ≤ C.weightedSize by
            let SN := b2SimplifyProgram (idSymInMap (m + 1)) C.program
            have hsz_SN : SN.size ≤ s := by
              have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap (m + 1)) (fun _ => none) C.program
              change SN.size + _ = C.size at h; omega
            have hwt_SN : SN.program.weightedSize ≤ C.weightedSize := by
              have h := b2SimplifyProgramOv_weighted_add_eliminated (idSymInMap (m + 1)) (fun _ => none) C.program
              change SN.program.weightedSize + _ = C.weightedSize at h; omega
            have hsound : ∀ x, (SN.env (C.outputs 0)).eval SN.program x = xor b (f x) := by
              intro x
              have h := b2SimplifyProgramOv_sound (idSymInMap (m + 1)) (fun _ => none) C.program x
                (fun _ _ h => by cases h) (C.outputs 0)
              have hin : (fun i => (idSymInMap (m + 1) i).eval .empty x) = x := by
                funext i; simp [idSymInMap, B2SymWire.eval]
              rw [hin] at h; exact h.trans (hcomp x)
            cases hout : SN.env (C.outputs 0) with
            | const c =>
                exfalso; obtain ⟨x, y, hxy⟩ := hq.nonconst (by omega)
                have hx := hsound x; rw [hout] at hx; have hy := hsound y; rw [hout] at hy
                simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
            | wire neg w =>
                let C' : B2Circuit (m + 1) 1 := ⟨SN.size, SN.program, fun _ => w⟩
                have hcomp' : ∀ x, C'.eval x 0 = xor (xor b neg) (f x) := by
                  intro x; have h := hsound x; rw [hout] at h; simp only [B2SymWire.eval] at h
                  change SN.program.trace x w = _
                  have h2 := (bool_xor_eq_iff neg (SN.program.trace x w) _).mp h
                  rw [h2]; cases b <;> cases neg <;> cases f x <;> rfl
                exact le_trans (hnorm_goal (xor b neg) C' hsz_SN
                  (b2SimplifyProgramOv_normalized (idSymInMap (m + 1)) (fun _ => none) C.program) hcomp') hwt_SN
          clear b C hsz hcomp
          intro b C hCsize hnorm hcomp
          have hsmaller : ∀ (b' : Bool) (C' : B2Circuit (m + 1) 1),
              C'.size < C.size → C'.weightedSize ≤ C.weightedSize →
              (∀ x, C'.eval x 0 = xor b' (f x)) →
              9 * (m + 1 - r) + 3 * r ≤ C.weightedSize := fun b' C' hlt hwt hcp =>
            le_trans (ih_s C'.size (by omega) b' C' rfl hcp) hwt
          by_cases hused : ∀ u : Fin C.size, C.outputs 0 = .gate u ∨
              ∃ v : Fin C.size, (C.program.lines v).left = .gate u ∨
                (C.program.lines v).right = .gate u
          · have hwin_1var : ∀ (i : Fin (m + 1)) (a : Bool),
                let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                9 ≤ C.program.gateSetWeight S.eliminated →
                9 * (m + 1 - r) + 3 * r ≤ C.weightedSize := by
              intro i a S hwt9
              have hsound : ∀ y : Fin m → Bool,
                  (S.env (C.outputs 0)).eval S.program y = xor b (restrictFn f i a y) := by
                intro y
                have h := b2SimplifyProgramOv_sound (b2RestrictInMap i a) (fun _ => none) C.program y
                  (fun _ _ h => by cases h) (C.outputs 0)
                rw [b2RestrictInMap_eval] at h
                exact h.trans (hcomp (i.insertNth a y))
              cases hout : S.env (C.outputs 0) with
              | const c =>
                  exfalso; obtain ⟨x, y, hxy⟩ := (hrec i a).nonconst (by omega)
                  have hx := hsound x; rw [hout] at hx; have hy := hsound y; rw [hout] at hy
                  simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
              | wire neg w =>
                  let C' : B2Circuit m 1 := ⟨S.size, S.program, fun _ => w⟩
                  have hcomp' : ∀ y, C'.eval y 0 = xor (xor b neg) (restrictFn f i a y) := by
                    intro y; have h := hsound y; rw [hout] at h; simp only [B2SymWire.eval] at h
                    change S.program.trace y w = _
                    have h2 := (bool_xor_eq_iff neg (S.program.trace y w) _).mp h
                    rw [h2]; cases b <;> cases neg <;> cases restrictFn f i a y <;> rfl
                  have hih := b2_weighted53_ge_of_hasAllQ23DownTo40 hr (hrec i a) (xor b neg) C' hcomp'
                  have hcons := b2SimplifyProgramOv_weighted_add_eliminated (b2RestrictInMap i a) (fun _ => none) C.program
                  change C'.weightedSize + C.program.gateSetWeight S.eliminated = C.weightedSize at hcons
                  omega
            by_cases hcase1 : ∃ (i : Fin (m + 1)) (g₁ g₂ g₃ : Fin C.size),
                g₁ ≠ g₂ ∧ g₁ ≠ g₃ ∧ g₂ ≠ g₃ ∧
                ((C.program.lines g₁).left = .input i ∨ (C.program.lines g₁).right = .input i) ∧
                ((C.program.lines g₂).left = .input i ∨ (C.program.lines g₂).right = .input i) ∧
                ((C.program.lines g₃).left = .input i ∨ (C.program.lines g₃).right = .input i)
            · obtain ⟨i, g₁, g₂, g₃, h12, h13, h23, hr1, hr2, hr3⟩ := hcase1
              apply hwin_1var i false
              let S := b2SimplifyProgram (b2RestrictInMap i false) C.program
              have hi_const : S.env (.input i) = .const false :=
                b2SimplifyProgramOv_env_input_const (b2RestrictInMap i false) i false
                  (b2RestrictInMap_self i false) (fun _ => none) C.program
              have he : ∀ u : Fin C.size,
                  ((C.program.lines u).left = .input i ∨ (C.program.lines u).right = .input i) →
                  u ∈ S.eliminated := fun u hru =>
                b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i false) (fun _ => none) C.program u false
                  (by rcases hru with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hi_const)
              have hsub : ({g₁, g₂, g₃} : Finset (Fin C.size)) ⊆ S.eliminated := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl <;> exact he v ‹_›
              have hcard : ({g₁, g₂, g₃} : Finset (Fin C.size)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
              have hwt3 := C.program.gateSetWeight_ge_three_mul (fun u => (hnorm u).2) {g₁, g₂, g₃}
              have hmono := C.program.gateSetWeight_mono hsub
              dsimp only [S] at hmono; omega
            · by_cases hcase2 : ∃ (i : Fin (m + 1)) (g₁ g₂ : Fin C.size),
                  g₁ ≠ g₂ ∧ isAndTypeB2Op (C.program.lines g₁).op = true ∧
                  ((C.program.lines g₁).left = .input i ∨ (C.program.lines g₁).right = .input i) ∧
                  ((C.program.lines g₂).left = .input i ∨ (C.program.lines g₂).right = .input i)
              · obtain ⟨i, g₁, g₂, h12, hg₁_and, hr1, hr2⟩ := hcase2
                have hctrl : ∃ a c : Bool,
                    let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                    g₁ ∈ S.eliminated ∧ S.env (.gate g₁) = .const c := by
                  rcases hr1 with hl | hr
                  · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_left hg₁_and
                    refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_left
                      (b2RestrictInMap i a) (fun _ => none) C.program g₁ a c rfl hc ?_⟩
                    rw [hl]; exact b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                      (b2RestrictInMap_self i a) (fun _ => none) C.program
                  · obtain ⟨a, c, hc, _⟩ := andType_exists_controlling_right hg₁_and
                    refine ⟨a, c, b2SimplifyProgramOv_const_of_controlling_right
                      (b2RestrictInMap i a) (fun _ => none) C.program g₁ a c rfl hc ?_⟩
                    rw [hr]; exact b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                      (b2RestrictInMap_self i a) (fun _ => none) C.program
                obtain ⟨a, c, hg₁_elim, hg₁_const⟩ := hctrl
                let S := b2SimplifyProgram (b2RestrictInMap i a) C.program
                have hi_const : S.env (.input i) = .const a :=
                  b2SimplifyProgramOv_env_input_const (b2RestrictInMap i a) i a
                    (b2RestrictInMap_self i a) (fun _ => none) C.program
                have hg₂_elim : g₂ ∈ S.eliminated :=
                  b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i a) (fun _ => none) C.program g₂ a
                    (by rcases hr2 with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hi_const)
                have hg₁_not_out : C.outputs 0 ≠ .gate g₁ := by
                  intro hout
                  obtain ⟨x, y, hxy⟩ := (hrec i a).nonconst (by omega)
                  have hsound : ∀ z : Fin m → Bool,
                      (S.env (C.outputs 0)).eval S.program z = xor b (restrictFn f i a z) := fun z => by
                    have h := b2SimplifyProgramOv_sound (b2RestrictInMap i a) (fun _ => none)
                      C.program z (fun _ _ h => by cases h) (C.outputs 0)
                    rw [b2RestrictInMap_eval] at h; exact h.trans (hcomp (i.insertNth a z))
                  have hx := hsound x; rw [hout, hg₁_const] at hx
                  have hy := hsound y; rw [hout, hg₁_const] at hy
                  simp only [B2SymWire.eval] at hx hy; exact hxy (bool_xor_inj (hx.symm.trans hy))
                by_cases hex_h : ∃ h : Fin C.size, h ≠ g₂ ∧
                    ((C.program.lines h).left = .gate g₁ ∨ (C.program.lines h).right = .gate g₁)
                · obtain ⟨h, hh_ne_g₂, hh_read⟩ := hex_h
                  have hg₁_ne_h : g₁ ≠ h := by
                    intro heq; subst heq
                    rcases hh_read with hl | hr
                    · have hlt := C.program.lines_left_lt g₁; rw [hl] at hlt; exact lt_irrefl _ hlt
                    · have hlt := C.program.lines_right_lt g₁; rw [hr] at hlt; exact lt_irrefl _ hlt
                  have hh_elim : h ∈ S.eliminated :=
                    b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i a) (fun _ => none) C.program h c
                      (by rcases hh_read with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hg₁_const)
                  apply hwin_1var i a
                  have hsub : ({g₁, g₂, h} : Finset (Fin C.size)) ⊆ S.eliminated := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl <;> assumption
                  have hcard : ({g₁, g₂, h} : Finset (Fin C.size)).card = 3 := by
                    rw [Finset.card_insert_of_notMem (by simp [h12, hg₁_ne_h]), Finset.card_pair hh_ne_g₂.symm]
                  have hwt3 := C.program.gateSetWeight_ge_three_mul (fun u => (hnorm u).2) {g₁, g₂, h}
                  have hmono := C.program.gateSetWeight_mono hsub
                  dsimp only [S] at hmono; omega
                · push Not at hex_h
                  have hg₂_reads_g₁ : (C.program.lines g₂).left = .gate g₁ ∨
                      (C.program.lines g₂).right = .gate g₁ := by
                    rcases hused g₁ with hout | ⟨v, hv⟩
                    · exact absurd hout hg₁_not_out
                    · by_cases hvg₂ : v = g₂
                      · subst hvg₂; exact hv
                      · rcases hv with hl | hr
                        · exact absurd hl (hex_h v hvg₂).1
                        · exact absurd hr (hex_h v hvg₂).2
                  have hg₁_lt_g₂ : g₁.val < g₂.val := by
                    rcases hg₂_reads_g₁ with hl | hr
                    · have hlt := C.program.lines_left_lt g₂; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt g₂; rw [hr] at hlt; exact hlt
                  have hw_other_ex : ∃ (w_other : B2Wire (m + 1) C.size) (op' : B2Op),
                      b2WireLt w_other g₁ ∧ b2WireLt w_other g₂ ∧
                      ∀ x : Fin (m + 1) → Bool,
                        op' (x i) (C.program.trace x w_other) = C.program.eval x g₂ := by
                    have htr_lt : ∀ ww : B2Wire (m + 1) C.size, b2WireLt ww g₁ → b2WireLt ww g₂ := fun ww hww => by
                      cases ww with | input _ => trivial | gate v => exact lt_trans hww hg₁_lt_g₂
                    rcases hr1 with h1l | h1r
                    · let w_o := (C.program.lines g₁).right
                      have hwlt1 : b2WireLt w_o g₁ := C.program.lines_right_lt g₁
                      have hwlt : b2WireLt w_o g₂ := htr_lt w_o hwlt1
                      rcases hg₂_reads_g₁ with h2l | h2r
                      · have h2r_i : (C.program.lines g₂).right = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exfalso; rw [h2l] at h2il; cases h2il
                          · exact h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op ((C.program.lines g₁).op a₁ a₂) a₁,
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l, h2r_i, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1l, B2Program.trace_input]⟩
                      · have h2l_i : (C.program.lines g₂).left = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exact h2il
                          · exfalso; rw [h2r] at h2ir; cases h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op a₁ ((C.program.lines g₁).op a₁ a₂),
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l_i, h2r, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1l, B2Program.trace_input]⟩
                    · let w_o := (C.program.lines g₁).left
                      have hwlt1 : b2WireLt w_o g₁ := C.program.lines_left_lt g₁
                      have hwlt : b2WireLt w_o g₂ := htr_lt w_o hwlt1
                      rcases hg₂_reads_g₁ with h2l | h2r
                      · have h2r_i : (C.program.lines g₂).right = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exfalso; rw [h2l] at h2il; cases h2il
                          · exact h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op ((C.program.lines g₁).op a₂ a₁) a₁,
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l, h2r_i, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1r, B2Program.trace_input]⟩
                      · have h2l_i : (C.program.lines g₂).left = .input i := by
                          rcases hr2 with h2il | h2ir
                          · exact h2il
                          · exfalso; rw [h2r] at h2ir; cases h2ir
                        exact ⟨w_o, fun a₁ a₂ => (C.program.lines g₂).op a₁ ((C.program.lines g₁).op a₂ a₁),
                          hwlt1, hwlt, fun x => by
                            rw [C.program.eval_eq_lines x g₂, h2l_i, h2r, B2Program.trace_gate,
                              B2Program.trace_input, C.program.eval_eq_lines x g₁, h1r, B2Program.trace_input]⟩
                  obtain ⟨w_other, op', hw_lt_g₁, hw_lt_g₂, hop'⟩ := hw_other_ex
                  obtain ⟨Q, hQ_ev, hQ_g₂, hQ_ne, hQ_lin, hQ_nl⟩ :=
                    b2_exists_replaceGate_on (fun _ => True) C.program g₂ op' (.input i) w_other
                      trivial hw_lt_g₂ (fun x _ => hop' x)
                  have hdead_Q : ∀ v : Fin C.size,
                      (Q.lines v).left ≠ .gate g₁ ∧ (Q.lines v).right ≠ .gate g₁ := by
                    intro v
                    by_cases hvg₂ : v = g₂
                    · subst hvg₂; rw [hQ_g₂]; refine ⟨by simp, fun hEq => ?_⟩
                      cases w_other with
                      | input _ => simp at hEq
                      | gate u =>
                          have hu : u = g₁ := by cases hEq; rfl
                          subst hu; exact Nat.lt_irrefl _ hw_lt_g₁
                    · rw [hQ_ne v hvg₂]; exact hex_h v hvg₂
                  obtain ⟨k, hk, Q', ρ, hρ_ev, _, hQ'_lin, hQ'_nl⟩ :=
                    b2_exists_deleteDeadGate Q g₁ (by omega) hdead_Q
                  let C' : B2Circuit (m + 1) 1 := ⟨k, Q', fun _ => ρ (C.outputs 0)⟩
                  have hC'_comp : ∀ x, C'.eval x 0 = xor b (f x) := fun x => by
                    change Q'.trace x (ρ (C.outputs 0)) = _
                    rw [hρ_ev x (C.outputs 0) hg₁_not_out]
                    have htr : Q.trace x (C.outputs 0) = C.program.trace x (C.outputs 0) := by
                      cases C.outputs 0 with
                      | input _ => rfl
                      | gate v => exact congrFun (hQ_ev x trivial) v
                    rw [htr]; exact hcomp x
                  have hC'_wt : C'.weightedSize ≤ C.weightedSize := by
                    have hQ_g₁ : Q.lines g₁ = C.program.lines g₁ := hQ_ne g₁ h12
                    rw [hQ_g₁] at hQ'_lin hQ'_nl
                    have hg₂_wt : 3 ≤ 5 * (if isLinearB2Op (C.program.lines g₂).op = true then 1 else 0) +
                        3 * (if isAndTypeB2Op (C.program.lines g₂).op = true then 1 else 0) := by
                      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g₂).2 with hl | ha
                      · simp [hl]; omega
                      · simp [ha]
                    have hop'_wt : 5 * (if isLinearB2Op op' = true then 1 else 0) +
                        3 * (if isAndTypeB2Op op' = true then 1 else 0) ≤ 5 := by
                      by_cases hl : isLinearB2Op op' = true
                      · have ha : isAndTypeB2Op op' = false := by unfold isAndTypeB2Op; simp [hl]
                        simp [hl, ha]
                      · split_ifs <;> simp_all
                    have hg₁_lin_f : isLinearB2Op (C.program.lines g₁).op = false := by
                      cases hl : isLinearB2Op (C.program.lines g₁).op
                      · rfl
                      · unfold isAndTypeB2Op at hg₁_and; simp [hl] at hg₁_and
                    simp only [hg₁_and, hg₁_lin_f, Bool.false_eq_true, ↓reduceIte, add_zero] at hQ'_lin hQ'_nl
                    dsimp only [C', B2Circuit.weightedSize, B2Program.weightedSize]
                    omega
                  exact hsmaller b C' (by change k < C.size; omega) hC'_wt hC'_comp
              · push Not at hcase1 hcase2
                have hCpos : 0 < C.size := by
                  by_contra h0
                  cases hout : C.outputs 0 with
                  | gate u => have := u.isLt; omega
                  | input k => exact hq.output_ne_input (by omega) hcomp k hout
                let g₀ : Fin C.size := ⟨0, hCpos⟩
                have hg₀_inputs : ∃ i₀ j₀ : Fin (m + 1),
                    (C.program.lines g₀).left = .input i₀ ∧ (C.program.lines g₀).right = .input j₀ ∧ i₀ ≠ j₀ := by
                  cases hl : (C.program.lines g₀).left with
                  | gate v => have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; simp [g₀, b2WireLt] at hlt
                  | input i₀ =>
                      cases hr : (C.program.lines g₀).right with
                      | gate v => have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; simp [g₀, b2WireLt] at hlt
                      | input j₀ => exact ⟨i₀, j₀, rfl, rfl, fun h => (hnorm g₀).1 (by rw [hl, hr, h])⟩
                obtain ⟨i₀, j₀, hgl₀, hgr₀, hij₀⟩ := hg₀_inputs
                obtain ⟨g', hg'ne, hg'r⟩ := hq.exists_other_reader_of_input_gate (by omega) hcomp g₀ hij₀ hgl₀ hgr₀
                have hex_i : ∃ i : Fin (m + 1),
                    ((C.program.lines g₀).left = .input i ∨ (C.program.lines g₀).right = .input i) ∧
                    ((C.program.lines g').left = .input i ∨ (C.program.lines g').right = .input i) := by
                  rcases hg'r with h1 | h2 | h3 | h4
                  · exact ⟨i₀, Or.inl hgl₀, Or.inl h1⟩
                  · exact ⟨i₀, Or.inl hgl₀, Or.inr h2⟩
                  · exact ⟨j₀, Or.inr hgr₀, Or.inl h3⟩
                  · exact ⟨j₀, Or.inr hgr₀, Or.inr h4⟩
                obtain ⟨i, hg₀_i, hg'_i⟩ := hex_i
                have hg₀_lin : isLinearB2Op (C.program.lines g₀).op = true := by
                  rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g₀).2 with hl | ha
                  · exact hl
                  · exfalso
                    have hcon := hcase2 i g₀ g' hg'ne.symm ha hg₀_i
                    rcases hg'_i with hli | hri <;> [exact hcon.1 hli; exact hcon.2 hri]
                have hg'_lin : isLinearB2Op (C.program.lines g').op = true := by
                  rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm g').2 with hl | ha
                  · exact hl
                  · exfalso
                    have hcon := hcase2 i g' g₀ hg'ne ha hg'_i
                    rcases hg₀_i with hli | hri <;> [exact hcon.1 hli; exact hcon.2 hri]
                apply hwin_1var i false
                let S := b2SimplifyProgram (b2RestrictInMap i false) C.program
                have hi_const : S.env (.input i) = .const false :=
                  b2SimplifyProgramOv_env_input_const (b2RestrictInMap i false) i false
                    (b2RestrictInMap_self i false) (fun _ => none) C.program
                have hg₀_elim : g₀ ∈ S.eliminated :=
                  b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i false) (fun _ => none) C.program g₀ false
                    (by rcases hg₀_i with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hi_const)
                have hg'_elim : g' ∈ S.eliminated :=
                  b2SimplifyProgramOv_elim_of_const_arg (b2RestrictInMap i false) (fun _ => none) C.program g' false
                    (by rcases hg'_i with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hi_const)
                have hsub : ({g₀, g'} : Finset (Fin C.size)) ⊆ S.eliminated := by
                  intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl <;> assumption
                have hwt_pair : C.program.gateSetWeight {g₀, g'} = 10 := by
                  rw [C.program.gateSetWeight_eq_sum_of_essential (fun u => (hnorm u).2),
                    Finset.sum_pair hg'ne.symm, hg₀_lin, hg'_lin]
                  simp
                have hmono := C.program.gateSetWeight_mono hsub
                dsimp only [S] at hmono; omega
          · push Not at hused
            obtain ⟨u, hu_not_out, hu_no_read⟩ := hused
            obtain ⟨k, hk, Q, ρ, hρ_ev, _, hQ_lin, hQ_nl⟩ :=
              b2_exists_deleteDeadGate C.program u (by omega) hu_no_read
            let C' : B2Circuit (m + 1) 1 := ⟨k, Q, fun _ => ρ (C.outputs 0)⟩
            have hC'_comp : ∀ x, C'.eval x 0 = xor b (f x) := fun x => by
              change Q.trace x (ρ (C.outputs 0)) = _
              rw [hρ_ev x (C.outputs 0) hu_not_out]; exact hcomp x
            have hC'_wt : C'.weightedSize ≤ C.weightedSize := by
              dsimp only [C', B2Circuit.weightedSize, B2Program.weightedSize]; omega
            exact hsmaller b C' (by change k < C.size; omega) hC'_wt hC'_comp

/-- **HEADLINE 46C — Full 16-Gate `B₂` Breakthrough on Literal `NIST P-521` Curve Membership
(`757 ≤ C.size`, `1,986 ≤ b2CircuitWeighted32_40 C`, & `2,979 ≤ C.weightedSize`,
`+97` Gates Past Shield 43's `660`!):** -/
theorem p521_isValidP521X_b2_size_ge_757 (b : Bool) (C : B2Circuit 521 1)
    (hcomp : ∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) :
    757 ≤ C.size ∧ 1986 ≤ b2CircuitWeighted32_40 C ∧ 2979 ≤ C.weightedSize := by
  have hsz := b2_size_ge_two_mul_sub_of_hasAllQ23DownTo40 (r := 285) (by decide)
    p521_isValidP521X_hasAllQ23DownTo_285 b C hcomp
  have hwt32 := b2_weighted32_ge_of_hasAllQ23DownTo40 (r := 285) (by decide)
    p521_isValidP521X_hasAllQ23DownTo_285 b C hcomp
  have hwt53 := b2_weighted53_ge_of_hasAllQ23DownTo40 (r := 285) (by decide)
    p521_isValidP521X_hasAllQ23DownTo_285 b C hcomp
  exact ⟨by omega, by omega, by omega⟩

/-- **HEADLINE 46D — Unconditional `460`-Dimensional (`Codimension ≤ 60`) Affine Disperser on
Literal `NIST P-521` `isValidP521XNat ∘ bitDecode` (`+13` Codimensions Past Shield 43's `47`!):**
Proved directly from Shield 28's `|walshCoeff p521ValidXSign520 S| ≤ 2⁻⁶¹`! -/
theorem p521_isValidX_affineDisperser_460 {c : ℕ} (hc : c ≤ 60)
    (H : Fin c → (Fin 520 → Bool)) (rhs : Fin c → ZMod 2)
    (hne : ∃ x : Fin 520 → Bool, ∀ r : Fin c, bitInner (H r) x = rhs r) :
    ∃ x y : Fin 520 → Bool,
      (∀ r : Fin c, bitInner (H r) x = rhs r) ∧
      (∀ r : Fin c, bitInner (H r) y = rhs r) ∧
      isValidP521XNat (bitDecode x) ≠ isValidP521XNat (bitDecode y) := by
  classical
  let A : Finset (Fin 520 → Bool) := Finset.univ.filter fun x => ∀ r : Fin c, bitInner (H r) x = rhs r
  let combH : (Fin c → Bool) → (Fin 520 → Bool) := fun lam i =>
    (∑ r : Fin c, if lam r then (if H r i then (1 : ZMod 2) else 0) else 0) == 1
  have hzmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z <;> [left; right] <;> rfl
  have hbitInner_comb : ∀ (lam : Fin c → Bool) (x : Fin 520 → Bool),
      bitInner (combH lam) x = ∑ r : Fin c, if lam r then bitInner (H r) x else 0 := by
    intro lam x
    unfold bitInner
    have hinner : ∀ i : Fin 520,
        RhoFloor.Frontier.Track25.boolToZ2 (combH lam i) * RhoFloor.Frontier.Track25.boolToZ2 (x i) =
        (∑ r : Fin c, if lam r = true then (if H r i = true then (1 : ZMod 2) else 0) else 0) *
          (if x i = true then (1 : ZMod 2) else 0) := by
      intro i
      set s : ZMod 2 := ∑ r : Fin c, if lam r = true then (if H r i = true then (1 : ZMod 2) else 0) else 0
      have hs : combH lam i = (s == 1) := rfl
      rw [hs]
      rcases hzmod2_cases s with hs0 | hs1 <;> [rw [hs0]; rw [hs1]] <;> cases x i <;> decide
    simp_rw [hinner, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases lam r
    · simp
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold RhoFloor.Frontier.Track25.boolToZ2
      cases H r i <;> cases x i <;> decide
  have hind : ∀ x : Fin 520 → Bool,
      (∑ lam : Fin c → Bool,
        z2SignR (∑ r : Fin c, if lam r then rhs r else 0) * z2SignR (bitInner (combH lam) x)) =
      if x ∈ A then (2 : ℝ) ^ c else 0 := by
    intro x
    have hmul : ∀ lam : Fin c → Bool,
        z2SignR (∑ r : Fin c, if lam r then rhs r else 0) * z2SignR (bitInner (combH lam) x) =
        ∏ r : Fin c, if lam r then z2SignR (rhs r + bitInner (H r) x) else 1 := by
      intro lam
      rw [hbitInner_comb, ← z2SignR_add, ← Finset.sum_add_distrib]
      have hsum_eq : (∑ r : Fin c, ((if lam r = true then rhs r else 0) +
          (if lam r = true then bitInner (H r) x else 0))) =
          ∑ r : Fin c, if lam r = true then rhs r + bitInner (H r) x else 0 :=
        Finset.sum_congr rfl fun r _ => by cases lam r <;> simp
      rw [hsum_eq]
      have hprod_z2 : ∀ (s : Finset (Fin c)) (g : Fin c → ZMod 2),
          z2SignR (∑ r ∈ s, g r) = ∏ r ∈ s, z2SignR (g r) := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp [z2SignR]
        | cons a s' _ ih => rw [Finset.sum_cons, Finset.prod_cons, z2SignR_add, ih]
      rw [hprod_z2]
      refine Finset.prod_congr rfl fun r _ => by cases lam r <;> simp [z2SignR]
    simp_rw [hmul]
    have hexp : ∀ (g : Fin c → ℝ),
        (∑ lam : Fin c → Bool, ∏ r : Fin c, if lam r then g r else 1) = ∏ r : Fin c, (1 + g r) := by
      intro g; symm
      have hcomm : (∏ r : Fin c, (1 + g r)) = ∏ r : Fin c, (g r + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      let eSub : Finset (Fin c) ≃ (Fin c → Bool) :=
        { toFun := fun s r => decide (r ∈ s)
          invFun := fun lam => Finset.univ.filter fun r => lam r = true
          left_inv := fun s => by ext r; simp
          right_inv := fun lam => by funext r; simp }
      refine Finset.sum_equiv eSub (by simp) fun s _ => ?_
      simp only [Finset.prod_const_one, mul_one]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r => r ∈ s)]
      have hf1 : (Finset.univ.filter fun r : Fin c => r ∈ s) = s := by ext r; simp
      rw [hf1]
      have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin c => r ∉ s),
          if eSub s r = true then g r else 1) = 1 :=
        Finset.prod_eq_one fun r hr => by simp [eSub, (Finset.mem_filter.mp hr).2]
      rw [h2, mul_one]
      exact Finset.prod_congr rfl fun r hr => by simp [eSub, hr]
    rw [hexp]
    by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceIte]
      have h2 : ∀ r : Fin c, 1 + z2SignR (rhs r + bitInner (H r) x) = 2 := by
        intro r
        have hr : bitInner (H r) x = rhs r := (Finset.mem_filter.mp hxA).2 r
        rw [hr]
        rcases hzmod2_cases (rhs r) with h0 | h1
        · rw [h0]; simp [z2SignR]; norm_num
        · rw [h1]; have : (1 : ZMod 2) + 1 = 0 := by decide
          rw [this]; simp [z2SignR]; norm_num
      simp_rw [h2]; simp
    · simp only [hxA, ↓reduceIte]
      have hex_ne : ∃ r : Fin c, bitInner (H r) x ≠ rhs r := by
        by_contra hall; push Not at hall
        exact hxA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨r₀, hr₀⟩ := hex_ne
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      have hne0 : rhs r₀ + bitInner (H r₀) x = 1 := by
        rcases hzmod2_cases (rhs r₀) with h0 | h1 <;> rcases hzmod2_cases (bitInner (H r₀) x) with k0 | k1
        · exact absurd (k0.trans h0.symm) hr₀
        · rw [h0, k1]; decide
        · rw [h1, k0]; decide
        · exact absurd (k1.trans h1.symm) hr₀
      rw [hne0]; simp [z2SignR]
  have hA_card : (2 : ℝ) ^ 460 ≤ (A.card : ℝ) := by
    obtain ⟨x₀, hx₀⟩ := hne
    have hsum_x :
        (∑ x : Fin 520 → Bool,
          ∑ lam : Fin c → Bool,
            z2SignR (∑ r : Fin c, if lam r then rhs r else 0) * z2SignR (bitInner (combH lam) x)) =
        (2 : ℝ) ^ c * (A.card : ℝ) := by
      simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : (Finset.univ.filter fun x : Fin 520 → Bool => x ∈ A) = A := by ext x; simp
      rw [this, mul_comm]
    rw [Finset.sum_comm] at hsum_x
    have hinner_x : ∀ lam : Fin c → Bool,
        (∑ x : Fin 520 → Bool, z2SignR (bitInner (combH lam) x)) =
        if combH lam = (fun _ => false) then (2 : ℝ) ^ 520 else 0 := by
      intro lam
      by_cases h0 : combH lam = (fun _ => false)
      · simp only [h0, ↓reduceIte]
        have hzero : ∀ x : Fin 520 → Bool, z2SignR (bitInner (fun _ => false) x) = 1 := fun x => by
          simp only [bitInner, RhoFloor.Frontier.Track25.boolToZ2, zero_mul, Finset.sum_const_zero,
            z2SignR, ↓reduceIte]
        simp_rw [hzero]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      · simp only [h0, ↓reduceIte]
        have hex_t : ∃ i₀ : Fin 520, combH lam i₀ = true := by
          by_contra hall; push Not at hall
          apply h0; funext i; exact Bool.eq_false_iff.mpr (hall i)
        obtain ⟨i₀, hi₀⟩ := hex_t
        let flipI : (Fin 520 → Bool) ≃ (Fin 520 → Bool) :=
          { toFun := fun x => Function.update x i₀ (!(x i₀))
            invFun := fun x => Function.update x i₀ (!(x i₀))
            left_inv := fun x => by funext i; by_cases hi : i = i₀ <;> simp [hi]
            right_inv := fun x => by funext i; by_cases hi : i = i₀ <;> simp [hi] }
        have hneg : ∀ x : Fin 520 → Bool,
            z2SignR (bitInner (combH lam) (flipI x)) = -z2SignR (bitInner (combH lam) x) := by
          intro x
          have hdiff : bitInner (combH lam) (flipI x) = bitInner (combH lam) x + 1 := by
            unfold bitInner
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hrest : (∑ i ∈ Finset.univ.erase i₀,
                RhoFloor.Frontier.Track25.boolToZ2 (combH lam i) *
                  RhoFloor.Frontier.Track25.boolToZ2 (flipI x i)) =
                ∑ i ∈ Finset.univ.erase i₀,
                RhoFloor.Frontier.Track25.boolToZ2 (combH lam i) *
                  RhoFloor.Frontier.Track25.boolToZ2 (x i) :=
              Finset.sum_congr rfl fun i hi => by
                simp [flipI, Function.update_of_ne (Finset.mem_erase.mp hi).1]
            rw [hrest]
            have hflip_i₀ : flipI x i₀ = !(x i₀) := by simp [flipI]
            have hi₀_eq : RhoFloor.Frontier.Track25.boolToZ2 (combH lam i₀) *
                RhoFloor.Frontier.Track25.boolToZ2 (flipI x i₀) =
                RhoFloor.Frontier.Track25.boolToZ2 (combH lam i₀) *
                  RhoFloor.Frontier.Track25.boolToZ2 (x i₀) + 1 := by
              rw [hi₀, hflip_i₀]; cases x i₀ <;> decide
            rw [hi₀_eq]; ring
          rw [hdiff, z2SignR_add]; simp [z2SignR]
        have hsum_eq : (∑ x : Fin 520 → Bool, z2SignR (bitInner (combH lam) x)) =
            -(∑ x : Fin 520 → Bool, z2SignR (bitInner (combH lam) x)) := by
          conv_lhs => rw [← Fintype.sum_equiv flipI _ _ (fun _ => rfl)]
          simp_rw [hneg, Finset.sum_neg_distrib]
        linarith
    have hterm_nn : ∀ lam : Fin c → Bool,
        0 ≤ z2SignR (∑ r : Fin c, if lam r then rhs r else 0) *
          ∑ x : Fin 520 → Bool, z2SignR (bitInner (combH lam) x) := by
      intro lam
      rw [hinner_x]
      split_ifs with h0
      · have hrhs0 : (∑ r : Fin c, if lam r then rhs r else 0) = 0 := by
          have h1 := hbitInner_comb lam x₀
          have h2 : (∑ r : Fin c, if lam r then bitInner (H r) x₀ else 0) =
              ∑ r : Fin c, if lam r then rhs r else 0 :=
            Finset.sum_congr rfl fun r _ => by rw [hx₀ r]
          rw [h2, h0] at h1
          simpa [bitInner, RhoFloor.Frontier.Track25.boolToZ2] using h1.symm
        rw [hrhs0]; simp [z2SignR]
      · simp
    have hlam0_val : z2SignR (∑ r : Fin c, if (fun _ : Fin c => false) r then rhs r else 0) *
        (∑ x : Fin 520 → Bool, z2SignR (bitInner (combH (fun _ => false)) x)) = (2 : ℝ) ^ 520 := by
      have hcomb0 : combH (fun _ => false) = (fun _ => false) := by funext i; simp [combH]
      rw [hinner_x, ite_eq_left_iff.mpr (fun h => absurd hcomb0 h)]
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, z2SignR, one_mul]
    have hge_520 : (2 : ℝ) ^ 520 ≤ (2 : ℝ) ^ c * (A.card : ℝ) := by
      rw [← hsum_x]
      have hrew : (∑ lam : Fin c → Bool, ∑ x : Fin 520 → Bool,
          z2SignR (∑ r : Fin c, if lam r then rhs r else 0) * z2SignR (bitInner (combH lam) x)) =
          ∑ lam : Fin c → Bool, z2SignR (∑ r : Fin c, if lam r then rhs r else 0) *
            ∑ x : Fin 520 → Bool, z2SignR (bitInner (combH lam) x) :=
        Finset.sum_congr rfl fun lam _ => (Finset.mul_sum _ _ _).symm
      rw [hrew, ← hlam0_val]
      exact Finset.single_le_sum (fun lam _ => hterm_nn lam) (Finset.mem_univ (fun _ : Fin c => false))
    have hc_le : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ 60 := pow_le_pow_right₀ (by norm_num) hc
    have h460 : (2 : ℝ) ^ 460 * (2 : ℝ) ^ c ≤ (2 : ℝ) ^ 520 := by
      calc (2 : ℝ) ^ 460 * (2 : ℝ) ^ c ≤ (2 : ℝ) ^ 460 * (2 : ℝ) ^ 60 :=
            mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = (2 : ℝ) ^ 520 := by rw [← pow_add]
    have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    nlinarith
  have hwalsh_520 : ∀ s : Fin 520 → Bool,
      |∑ x : Fin 520 → Bool, p521ValidXSign520 x * z2SignR (bitInner s x)| ≤ (2 : ℝ) ^ 459 := by
    intro s
    let S_mask : Finset (Fin 520) := Finset.univ.filter fun i => s i = true
    have hchar_eq : ∀ x : Fin 520 → Bool,
        z2SignR (bitInner s x) = InverseU3ClosureAndQac0Floor.walshChar S_mask x := by
      intro x
      unfold bitInner InverseU3ClosureAndQac0Floor.walshChar
      have hflt : (∑ i : Fin 520, RhoFloor.Frontier.Track25.boolToZ2 (s i) *
            RhoFloor.Frontier.Track25.boolToZ2 (x i)) =
          ∑ i ∈ S_mask, RhoFloor.Frontier.Track25.boolToZ2 (x i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 520 => s i = true)]
        have h0 : (∑ i ∈ Finset.univ.filter (fun i : Fin 520 => ¬ s i = true),
            RhoFloor.Frontier.Track25.boolToZ2 (s i) * RhoFloor.Frontier.Track25.boolToZ2 (x i)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hsf : s i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
            simp [hsf, RhoFloor.Frontier.Track25.boolToZ2]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hst : s i = true := (Finset.mem_filter.mp hi).2
        simp [hst, RhoFloor.Frontier.Track25.boolToZ2]
      rw [hflt]
      have hind_s : ∀ U : Finset (Fin 520),
          z2SignR (∑ i ∈ U, RhoFloor.Frontier.Track25.boolToZ2 (x i)) =
          ∏ i ∈ U, (if x i = true then (-1 : ℝ) else 1) := by
        intro U; induction U using Finset.cons_induction with
        | empty => simp [z2SignR]
        | cons a U' _ ih =>
            rw [Finset.sum_cons, Finset.prod_cons, z2SignR_add, ih]
            congr 1
            cases x a <;> simp [z2SignR, RhoFloor.Frontier.Track25.boolToZ2]
      exact hind_s S_mask
    simp_rw [hchar_eq]
    have hflat := p521_singleKey_walsh_flat_unconditional S_mask
    unfold InverseU3ClosureAndQac0Floor.walshCoeff at hflat
    have hrew : (∑ x : Fin 520 → Bool, p521ValidXSign520 x *
        InverseU3ClosureAndQac0Floor.walshChar S_mask x) =
        (2 : ℝ) ^ 520 * (((2 : ℝ) ^ 520)⁻¹ *
          ∑ x : Fin 520 → Bool, p521ValidXSign520 x *
            InverseU3ClosureAndQac0Floor.walshChar S_mask x) := by
      have hne520 : (2 : ℝ) ^ 520 ≠ 0 := by positivity
      field_simp [hne520]
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 520)]
    calc (2 : ℝ) ^ 520 * |((2 : ℝ) ^ 520)⁻¹ *
          ∑ x : Fin 520 → Bool, p521ValidXSign520 x *
            InverseU3ClosureAndQac0Floor.walshChar S_mask x|
        ≤ (2 : ℝ) ^ 520 * ((2 : ℝ) ^ 61)⁻¹ :=
          mul_le_mul_of_nonneg_left hflat (by positivity)
      _ = (2 : ℝ) ^ 459 := by
          rw [show (520 : ℕ) = 459 + 61 by rfl, pow_add]
          have hne61 : (2 : ℝ) ^ 61 ≠ 0 := by positivity
          field_simp [hne61]
  have hwalsh_A : |∑ x ∈ A, p521ValidXSign520 x| ≤ (2 : ℝ) ^ 459 := by
    have h2c_eq : (2 : ℝ) ^ c * (∑ x ∈ A, p521ValidXSign520 x) =
        ∑ lam : Fin c → Bool,
          z2SignR (∑ r : Fin c, if lam r then rhs r else 0) *
            ∑ x : Fin 520 → Bool, p521ValidXSign520 x * z2SignR (bitInner (combH lam) x) := by
      calc (2 : ℝ) ^ c * (∑ x ∈ A, p521ValidXSign520 x)
          = ∑ x ∈ A, p521ValidXSign520 x * (2 : ℝ) ^ c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ x : Fin 520 → Bool, p521ValidXSign520 x * (if x ∈ A then (2 : ℝ) ^ c else 0) := by
            have hmul_ite : ∀ x : Fin 520 → Bool,
                p521ValidXSign520 x * (if x ∈ A then (2 : ℝ) ^ c else 0) =
                if x ∈ A then p521ValidXSign520 x * (2 : ℝ) ^ c else 0 := fun _ => by split_ifs <;> ring
            simp_rw [hmul_ite, ← Finset.sum_filter]
            have : (Finset.univ.filter fun x : Fin 520 → Bool => x ∈ A) = A := by ext x; simp
            rw [this]
        _ = ∑ x : Fin 520 → Bool, p521ValidXSign520 x *
              ∑ lam : Fin c → Bool,
                z2SignR (∑ r : Fin c, if lam r then rhs r else 0) * z2SignR (bitInner (combH lam) x) := by
            simp_rw [hind]
        _ = ∑ x : Fin 520 → Bool, ∑ lam : Fin c → Bool,
              z2SignR (∑ r : Fin c, if lam r then rhs r else 0) *
                (p521ValidXSign520 x * z2SignR (bitInner (combH lam) x)) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
    have h2c_le : (2 : ℝ) ^ c * |∑ x ∈ A, p521ValidXSign520 x| ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ 459 := by
      have h1 : (2 : ℝ) ^ c * |∑ x ∈ A, p521ValidXSign520 x| =
          |(2 : ℝ) ^ c * (∑ x ∈ A, p521ValidXSign520 x)| := by
        rw [abs_mul, abs_of_pos h2c_pos]
      rw [h1, h2c_eq]
      calc |∑ lam : Fin c → Bool,
              z2SignR (∑ r : Fin c, if lam r then rhs r else 0) *
                ∑ x : Fin 520 → Bool, p521ValidXSign520 x * z2SignR (bitInner (combH lam) x)|
          ≤ ∑ lam : Fin c → Bool,
              |z2SignR (∑ r : Fin c, if lam r then rhs r else 0) *
                ∑ x : Fin 520 → Bool, p521ValidXSign520 x * z2SignR (bitInner (combH lam) x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _lam : Fin c → Bool, (2 : ℝ) ^ 459 := by
            refine Finset.sum_le_sum fun lam _ => ?_
            rw [abs_mul]
            have hz_abs : |z2SignR (∑ r : Fin c, if lam r then rhs r else 0)| = 1 := by
              rcases hzmod2_cases (∑ r : Fin c, if lam r then rhs r else 0) with h0 | h1 <;>
                [rw [h0]; rw [h1]] <;> simp [z2SignR]
            rw [hz_abs, one_mul]
            exact hwalsh_520 (combH lam)
        _ = (2 : ℝ) ^ c * (2 : ℝ) ^ 459 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  obtain ⟨x₀, hx₀⟩ := hne
  by_contra hconst
  push Not at hconst
  have hall_eq : ∀ x ∈ A, p521ValidXSign520 x = p521ValidXSign520 x₀ := by
    intro x hx
    unfold p521ValidXSign520
    have hv := hconst x x₀ (Finset.mem_filter.mp hx).2 hx₀
    change (GoldreichLevin.boolSign (isValidP521XNat (bitDecode x)) : ℝ) =
      (GoldreichLevin.boolSign (isValidP521XNat (bitDecode x₀)) : ℝ)
    rw [hv]
  have hsum_const : ∑ x ∈ A, p521ValidXSign520 x = (A.card : ℝ) * p521ValidXSign520 x₀ := by
    rw [Finset.sum_congr rfl hall_eq, Finset.sum_const, nsmul_eq_mul]
  have habs_sign : |p521ValidXSign520 x₀| = 1 := by
    unfold p521ValidXSign520 GoldreichLevin.boolSign
    cases isValidP521XNat (decodeNat x₀) <;> norm_num
  have habs_eq : |∑ x ∈ A, p521ValidXSign520 x| = (A.card : ℝ) := by
    rw [hsum_const, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), habs_sign, mul_one]
  have h459_lt : (2 : ℝ) ^ 459 < (2 : ℝ) ^ 460 := pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

end Section1BurgessWeilSubcube


/-! ============================================================================
## Section 2: Pure-Constant `3.5`-Gates/Step All-AND (`U₂`) Gate-Elimination Engine
Breaking `2n = 1,042` (`1,112 ≤ binaryGateCount C` & `1,121 ≤ C.size` on `isValidP521XBool521`!)
& Sharp Razborov–Rudich Non-Naturality at `s = 1,111`
============================================================================ -/

section Section2U2Beyond2n

set_option exponentiation.threshold 522

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.ConcreteCircuitPush5
open RhoFloor.ConcreteCircuitPush6
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521GateElimBeyond782Floor
open RhoFloor.P521GateWallBreakthrough

/-! ### 2.1 `B2Op` Algebraic Lemmas for Shared-Input Rewiring & Same-Input Pair Elimination -/

private lemma bool_eq_not_of_ne_46 {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

private lemma andType_not_linear_46 {op : B2Op} (h : isAndTypeB2Op op = true) :
    isLinearB2Op op = false := by
  unfold isAndTypeB2Op at h
  cases hl : isLinearB2Op op <;> simp_all

private lemma andType_nonctrl_left_eq_xor {op : B2Op} {cL cR maj : Bool}
    (hmin : ∀ a b : Bool, op a b = !maj ↔ (a = !cL ∧ b = !cR)) :
    ∃ neg : Bool, ∀ b : Bool, op (!cL) b = xor neg b := by
  have h1 : op (!cL) (!cR) = !maj := (hmin (!cL) (!cR)).mpr ⟨rfl, rfl⟩
  have h2 : op (!cL) cR = maj := andType_ctrl_right_p6 hmin (!cL)
  refine ⟨xor (!cR) (!maj), fun b => ?_⟩
  cases cR <;> cases maj <;> cases b <;> simp_all

private lemma andType_nonctrl_right_eq_xor {op : B2Op} {cL cR maj : Bool}
    (hmin : ∀ a b : Bool, op a b = !maj ↔ (a = !cL ∧ b = !cR)) :
    ∃ neg : Bool, ∀ a : Bool, op a (!cR) = xor neg a := by
  have h1 : op (!cL) (!cR) = !maj := (hmin (!cL) (!cR)).mpr ⟨rfl, rfl⟩
  have h2 : op cL (!cR) = maj := andType_ctrl_left_p6 hmin (!cR)
  refine ⟨xor (!cL) (!maj), fun a => ?_⟩
  cases cL <;> cases maj <;> cases a <;> simp_all

/-- Universal 2-gate 2-wire all-AND closure: composing ANY two `AND`-type operations `op₁, op₂`
with shared first argument `a` (under arbitrary literal polarities `n₁, n₂, n₃`) NEVER produces
`XOR` or `XNOR` (`isLinearB2Op = false`)! -/
private lemma andType_shared_comp_not_linear {op₁ op₂ : B2Op}
    (h1 : isAndTypeB2Op op₁ = true) (h2 : isAndTypeB2Op op₂ = true)
    (n₁ n₂ n₃ : Bool) :
    isLinearB2Op (fun a b => op₁ (xor n₁ a) (xor n₂ (op₂ (xor n₃ a) b))) = false ∧
    isLinearB2Op (fun a b => op₁ (xor n₁ a) (xor n₂ (op₂ b (xor n₃ a)))) = false ∧
    isLinearB2Op (fun a b => op₁ (xor n₂ (op₂ (xor n₃ a) b)) (xor n₁ a)) = false ∧
    isLinearB2Op (fun a b => op₁ (xor n₂ (op₂ b (xor n₃ a))) (xor n₁ a)) = false := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h1 h2
  unfold isLinearB2Op
  cases h1_00 : op₁ false false <;> cases h1_01 : op₁ false true <;>
    cases h1_10 : op₁ true false <;> cases h1_11 : op₁ true true
  all_goals simp [h1_00, h1_01, h1_10, h1_11] at h1
  all_goals
    cases h2_00 : op₂ false false <;> cases h2_01 : op₂ false true <;>
      cases h2_10 : op₂ true false <;> cases h2_11 : op₂ true true
    all_goals simp [h2_00, h2_01, h2_10, h2_11] at h2
    all_goals
      cases n₁ <;> cases n₂ <;> cases n₃ <;>
        simp [h1_00, h1_01, h1_10, h1_11, h2_00, h2_01, h2_10, h2_11]

/-- For ANY pair of `AND`-type operations `(op₀, op₁)` on `(x, y)`, EITHER they agree on the
diagonal `(false, false) = (true, true)` or anti-diagonal `(false, true) = (true, false)`, OR
some 1-variable constant restriction makes BOTH `op₀` and `op₁` constant! -/
private lemma andType_pair_const_or_diag {op₀ op₁ : B2Op}
    (h0 : isAndTypeB2Op op₀ = true) (h1 : isAndTypeB2Op op₁ = true) :
    (op₀ false false = op₀ true true ∧ op₁ false false = op₁ true true) ∨
    (op₀ false true = op₀ true false ∧ op₁ false true = op₁ true false) ∨
    (∃ v c₀ c₁ : Bool, (∀ b, op₀ v b = c₀) ∧ (∀ b, op₁ v b = c₁)) ∨
    (∃ v c₀ c₁ : Bool, (∀ a, op₀ a v = c₀) ∧ (∀ a, op₁ a v = c₁)) := by
  obtain ⟨cL0, cR0, m0, hm0⟩ := andType_unique_minority_p6 h0
  obtain ⟨cL1, cR1, m1, hm1⟩ := andType_unique_minority_p6 h1
  by_cases hL : cL0 = cL1
  · subst hL
    exact Or.inr (Or.inr (Or.inl ⟨cL0, m0, m1, andType_ctrl_left_p6 hm0, andType_ctrl_left_p6 hm1⟩))
  · by_cases hR : cR0 = cR1
    · subst hR
      exact Or.inr (Or.inr (Or.inr ⟨cR0, m0, m1, andType_ctrl_right_p6 hm0, andType_ctrl_right_p6 hm1⟩))
    · -- Opposite controlling polarities on BOTH ports: `cL1 = !cL0` and `cR1 = !cR0`!
      have hL' : cL1 = !cL0 := by cases cL0 <;> cases cL1 <;> simp_all
      have hR' : cR1 = !cR0 := by cases cR0 <;> cases cR1 <;> simp_all
      subst hL'; subst hR'
      -- Now `!cL0 = !cR0` makes BOTH constant on `(0,1)` and `(1,0)`, while `!cL0 ≠ !cR0` makes BOTH constant on `(0,0)` and `(1,1)`!
      by_cases hsame : cL0 = cR0
      · subst hsame
        right; left
        cases cL0
        · exact ⟨(andType_ctrl_left_p6 hm0 true).trans (andType_ctrl_right_p6 hm0 true).symm,
            (andType_ctrl_right_p6 hm1 false).trans (andType_ctrl_left_p6 hm1 false).symm⟩
        · exact ⟨(andType_ctrl_right_p6 hm0 false).trans (andType_ctrl_left_p6 hm0 false).symm,
            (andType_ctrl_left_p6 hm1 true).trans (andType_ctrl_right_p6 hm1 true).symm⟩
      · left
        have hdiff : cR0 = !cL0 := by cases cL0 <;> cases cR0 <;> simp_all
        subst hdiff
        cases cL0
        · exact ⟨(andType_ctrl_left_p6 hm0 false).trans (andType_ctrl_right_p6 hm0 true).symm,
            (andType_ctrl_right_p6 hm1 false).trans (andType_ctrl_left_p6 hm1 true).symm⟩
        · exact ⟨(andType_ctrl_right_p6 hm0 false).trans (andType_ctrl_left_p6 hm0 true).symm,
            (andType_ctrl_left_p6 hm1 false).trans (andType_ctrl_right_p6 hm1 true).symm⟩

/-! ### 2.2 Subcube Separation, Essential-Input Base Bound, & Fixed-Dimension Input Maps -/

/-- Subcube membership predicate on `Fin 521 → Bool`: inactive bits outside `U` match `bg`. -/
def OnSubcube521 (U : Finset (Fin 521)) (bg : Fin 521 → Bool) (z : Fin 521 → Bool) : Prop :=
  ∀ k : Fin 521, k ∉ U → z k = bg k

private lemma onSubcube521_erase_one {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    {x : Fin 521} (hxU : x ∈ U) {a : Bool} {z : Fin 521 → Bool}
    (hz : OnSubcube521 (U.erase x) (Function.update bg x a) z) :
    OnSubcube521 U bg z ∧ z x = a := by
  refine ⟨fun k hkU => ?_, ?_⟩
  · have hkx : k ≠ x := fun h => hkU (h ▸ hxU)
    have hk_er : k ∉ U.erase x := fun hm => hkU (Finset.mem_of_mem_erase hm)
    simpa [Function.update_of_ne hkx] using hz k hk_er
  · simpa using hz x (Finset.notMem_erase x U)

private lemma onSubcube521_erase_two {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    {x y : Fin 521} (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) {a b : Bool} {z : Fin 521 → Bool}
    (hz : OnSubcube521 ((U.erase x).erase y) (Function.update (Function.update bg x a) y b) z) :
    OnSubcube521 U bg z ∧ z x = a ∧ z y = b := by
  have hy_er : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
  obtain ⟨hz1, hzy⟩ := onSubcube521_erase_one hy_er hz
  obtain ⟨hz0, hzx⟩ := onSubcube521_erase_one hxU hz1
  exact ⟨hz0, hzx, hzy⟩

/-- On ANY subcube `(U, bg)` of dimension `284 ≤ U.card`, EVERY active coordinate `i ∈ U` is
essential for `isValidP521XBool521`! -/
private lemma p521_subcube_coord_essential {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 284 ≤ U.card) {i : Fin 521} (hi : i ∈ U) :
    ∃ z : Fin 521 → Bool, OnSubcube521 U bg z ∧
      isValidP521XBool521 (Function.update z i false) ≠
      isValidP521XBool521 (Function.update z i true) := by
  have her_card : 283 ≤ (U.erase i).card := by
    rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq her_card
  have hi_not_T : i ∉ T := fun hm => (Finset.mem_erase.mp (hT_sub hm)).1 rfl
  let S : Fin 521 → Bool := fun j => decide (j ∈ T)
  have hS_card : (Finset.univ.filter fun j : Fin 521 => S j = true).card = 283 := by
    have hflt : (Finset.univ.filter fun j : Fin 521 => S j = true) = T := by
      ext j; simp [S]
    rw [hflt, hT_card]
  let base : Fin 521 → Bool := fun j => if j ∈ T then false else bg j
  let c₁ : Fin 521 → Bool := Function.update base i false
  let c₂ : Fin 521 → Bool := Function.update base i true
  have hc₁ : ∀ j, S j = true → c₁ j = false := by
    intro j hj
    have hjT : j ∈ T := by simpa [S] using hj
    have hji : j ≠ i := fun h => hi_not_T (h ▸ hjT)
    simp [c₁, base, Function.update_of_ne hji, hjT]
  have hc₂ : ∀ j, S j = true → c₂ j = false := by
    intro j hj
    have hjT : j ∈ T := by simpa [S] using hj
    have hji : j ≠ i := fun h => hi_not_T (h ▸ hjT)
    simp [c₂, base, Function.update_of_ne hji, hjT]
  have hne : c₁ ≠ c₂ := by
    intro heq
    have h := congrFun heq i
    simp [c₁, c₂] at h
  obtain ⟨zT, hzT_false, hsep⟩ :=
    p521_isValidP521XBool521_subcube_shift_ne_283 S hS_card c₁ c₂ hc₁ hc₂ hne
  let z : Fin 521 → Bool := fun j => if j ∈ T then zT j else bg j
  have hz_sub : OnSubcube521 U bg z := by
    intro k hkU
    have hkT : k ∉ T := fun hm => hkU (Finset.mem_of_mem_erase (hT_sub hm))
    simp [z, hkT]
  have h1 : (fun j => if S j then zT j else c₁ j) = Function.update z i false := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [S, hi_not_T, c₁]
    · by_cases hjT : j ∈ T
      · simp [S, hjT, z, Function.update_of_ne hji]
      · simp [S, hjT, z, c₁, base, Function.update_of_ne hji]
  have h2 : (fun j => if S j then zT j else c₂ j) = Function.update z i true := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [S, hi_not_T, c₂]
    · by_cases hjT : j ∈ T
      · simp [S, hjT, z, Function.update_of_ne hji]
      · simp [S, hjT, z, c₂, base, Function.update_of_ne hji]
  rw [h1, h2] at hsep
  exact ⟨z, hz_sub, hsep⟩

/-- On ANY subcube `(U, bg)` of dimension `285 ≤ U.card`, EVERY pair `x ≠ y ∈ U` and EVERY pair of
distinct 2-bit assignments `p ≠ q` are separated by `isValidP521XBool521`! -/
private lemma p521_subcube_strongSep {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 285 ≤ U.card) {x y : Fin 521} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (p q : Bool × Bool) (hpq : p ≠ q) :
    ∃ z : Fin 521 → Bool, OnSubcube521 U bg z ∧
      isValidP521XBool521 (Function.update (Function.update z x p.1) y p.2) ≠
      isValidP521XBool521 (Function.update (Function.update z x q.1) y q.2) := by
  have hy_er : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have her_card : 283 ≤ ((U.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hx]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq her_card
  have hx_not_T : x ∉ T := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT_sub hm))).1 rfl
  have hy_not_T : y ∉ T := fun hm => (Finset.mem_erase.mp (hT_sub hm)).1 rfl
  let S : Fin 521 → Bool := fun j => decide (j ∈ T)
  have hS_card : (Finset.univ.filter fun j : Fin 521 => S j = true).card = 283 := by
    have hflt : (Finset.univ.filter fun j : Fin 521 => S j = true) = T := by ext j; simp [S]
    rw [hflt, hT_card]
  let base : Fin 521 → Bool := fun j => if j ∈ T then false else bg j
  let c₁ : Fin 521 → Bool := Function.update (Function.update base x p.1) y p.2
  let c₂ : Fin 521 → Bool := Function.update (Function.update base x q.1) y q.2
  have hc₁ : ∀ j, S j = true → c₁ j = false := by
    intro j hj
    have hjT : j ∈ T := by simpa [S] using hj
    have hjx : j ≠ x := fun h => hx_not_T (h ▸ hjT)
    have hjy : j ≠ y := fun h => hy_not_T (h ▸ hjT)
    simp [c₁, base, Function.update_of_ne hjy, Function.update_of_ne hjx, hjT]
  have hc₂ : ∀ j, S j = true → c₂ j = false := by
    intro j hj
    have hjT : j ∈ T := by simpa [S] using hj
    have hjx : j ≠ x := fun h => hx_not_T (h ▸ hjT)
    have hjy : j ≠ y := fun h => hy_not_T (h ▸ hjT)
    simp [c₂, base, Function.update_of_ne hjy, Function.update_of_ne hjx, hjT]
  have hne : c₁ ≠ c₂ := by
    intro heq
    apply hpq
    have hx_eq := congrFun heq x
    have hy_eq := congrFun heq y
    simp only [c₁, c₂, Function.update_of_ne hxy, Function.update_self] at hx_eq hy_eq
    exact Prod.ext hx_eq hy_eq
  obtain ⟨zT, _, hsep⟩ :=
    p521_isValidP521XBool521_subcube_shift_ne_283 S hS_card c₁ c₂ hc₁ hc₂ hne
  let z : Fin 521 → Bool := fun j => if j ∈ T then zT j else bg j
  have hz_sub : OnSubcube521 U bg z := by
    intro k hkU
    have hkT : k ∉ T := fun hm =>
      hkU (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hT_sub hm)))
    simp [z, hkT]
  have h1 : (fun j => if S j then zT j else c₁ j) =
      Function.update (Function.update z x p.1) y p.2 := by
    funext j
    by_cases hjy : j = y
    · subst hjy; simp [S, hy_not_T, c₁]
    · by_cases hjx : j = x
      · subst hjx; simp [S, hx_not_T, c₁, Function.update_of_ne hjy]
      · by_cases hjT : j ∈ T <;>
          simp [S, hjT, z, c₁, base, Function.update_of_ne hjy, Function.update_of_ne hjx]
  have h2 : (fun j => if S j then zT j else c₂ j) =
      Function.update (Function.update z x q.1) y q.2 := by
    funext j
    by_cases hjy : j = y
    · subst hjy; simp [S, hy_not_T, c₂]
    · by_cases hjx : j = x
      · subst hjx; simp [S, hx_not_T, c₂, Function.update_of_ne hjy]
      · by_cases hjT : j ∈ T <;>
          simp [S, hjT, z, c₂, base, Function.update_of_ne hjy, Function.update_of_ne hjx]
  rw [h1, h2] at hsep
  exact ⟨z, hz_sub, hsep⟩

/-- On ANY subcube `(U, bg)` of dimension `284 ≤ U.card`, `isValidP521XBool521` is non-constant,
every `i ∈ U` lies in `C.program.wireSupport (C.outputs 0)`, `U.card ≤ C.size + 1`, and
`C.outputs 0` cannot be an input wire! -/
private lemma p521_subcube_base_size_and_output {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 284 ≤ U.card) (b : Bool) (C : B2Circuit 521 1)
    (hcomp : ∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
      C.eval z 0 = xor b (isValidP521XBool521 z)) :
    (∃ z₁ z₂ : Fin 521 → Bool, OnSubcube521 U bg z₁ ∧ OnSubcube521 U bg z₂ ∧
      isValidP521XBool521 z₁ ≠ isValidP521XBool521 z₂) ∧
    U.card - 1 ≤ C.size ∧
    (∀ k : Fin 521, C.outputs 0 ≠ .input k) := by
  have hsub_supp : U ⊆ C.program.wireSupport (C.outputs 0) := by
    intro i hi
    by_contra hni
    obtain ⟨z, hz, hsep⟩ := p521_subcube_coord_essential hU hi
    have hz0 : OnSubcube521 U bg (Function.update z i false) := fun k hk => by
      rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi))]; exact hz k hk
    have hz1 : OnSubcube521 U bg (Function.update z i true) := fun k hk => by
      rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi))]; exact hz k hk
    have htr : C.program.trace (Function.update z i false) (C.outputs 0) =
        C.program.trace (Function.update z i true) (C.outputs 0) :=
      C.program.dependsOn_trace (C.outputs 0) fun k hk => by
        have hki : k ≠ i := fun h => hni (by rw [← h]; exact hk)
        simp [Function.update_of_ne hki]
    have hc0 := hcomp _ hz0
    have hc1 := hcomp _ hz1
    change C.program.trace _ (C.outputs 0) = _ at hc0 hc1
    rw [hc0, hc1] at htr
    exact hsep (bool_xor_inj htr)
  have hex_i : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨z, hz, hsep⟩ := p521_subcube_coord_essential hU hi₀
  have hz0 : OnSubcube521 U bg (Function.update z i₀ false) := fun k hk => by
    rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi₀))]; exact hz k hk
  have hz1 : OnSubcube521 U bg (Function.update z i₀ true) := fun k hk => by
    rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi₀))]; exact hz k hk
  have hcard_supp : U.card ≤ (C.program.wireSupport (C.outputs 0)).card :=
    Finset.card_le_card hsub_supp
  have htree := C.program.wireSupport_card_le_size_add_one (C.outputs 0)
  refine ⟨⟨_, _, hz0, hz1, hsep⟩, by omega, fun k hout => ?_⟩
  rw [hout] at hcard_supp
  simp only [B2Program.wireSupport, Finset.card_singleton] at hcard_supp
  omega

/-- Subcube input map fixing every `k ∉ U` to `.const (bg k)` and keeping `k ∈ U` as `.input k`. -/
private def b2SubcubeInMap (U : Finset (Fin 521)) (bg : Fin 521 → Bool) :
    Fin 521 → B2SymWire 521 0 :=
  fun k => if k ∈ U then .wire false (.input k) else .const (bg k)

private lemma b2SubcubeInMap_eval (U : Finset (Fin 521)) (bg z : Fin 521 → Bool)
    (hz : OnSubcube521 U bg z) :
    (fun k => (b2SubcubeInMap U bg k).eval .empty z) = z := by
  funext k; unfold b2SubcubeInMap
  split_ifs with hk
  · simp [B2SymWire.eval]
  · simp [B2SymWire.eval, hz k hk]

/-- 2-variable fixed-dimension input map fixing `x ↦ .const a` and `y ↦ .const b` (`x ≠ y`). -/
private def b2FixTwoInMap (x : Fin 521) (a : Bool) (y : Fin 521) (b : Bool) :
    Fin 521 → B2SymWire 521 0 :=
  fun k => if k = x then .const a else if k = y then .const b else .wire false (.input k)

private lemma b2FixTwoInMap_eval {x y : Fin 521} (hxy : x ≠ y) (a b : Bool)
    (z : Fin 521 → Bool) (hzx : z x = a) (hzy : z y = b) :
    (fun k => (b2FixTwoInMap x a y b k).eval .empty z) = z := by
  funext k; unfold b2FixTwoInMap
  by_cases hkx : k = x
  · subst hkx; simp [B2SymWire.eval, hzx]
  · by_cases hky : k = y
    · subst hky; simp [hkx, B2SymWire.eval, hzy]
    · simp [hkx, hky, B2SymWire.eval]

/-! ### 2.3 Normalization (`N1`–`N3`), Wire-Rank Termination, & In-Place Dead-Gate Zeroing -/

private lemma b2SymUnary_inputs_in_U (U : Finset (Fin 521)) {k : ℕ} (f : Bool → Bool)
    (w : B2Wire 521 k) (hw : ∀ a : Fin 521, w = .input a → a ∈ U) :
    ∀ neg a, b2SymUnary f w = .wire neg (.input a) → a ∈ U := by
  unfold b2SymUnary
  cases f false <;> cases f true <;> intro neg a heq <;> simp at heq
  · exact hw a heq.2
  · exact hw a heq.2

/-- After `b2SimplifyProgram (b2SubcubeInMap U bg) P`, NO kept gate ever reads `.input a` with `a ∉ U`! -/
private lemma b2SimplifyProgram_subcube_inputs_in_U (U : Finset (Fin 521)) (bg : Fin 521 → Bool) :
    ∀ {g : ℕ} (P : B2Program 521 g),
      (∀ w neg a, (b2SimplifyProgram (b2SubcubeInMap U bg) P).env w = .wire neg (.input a) → a ∈ U) ∧
      (∀ u : Fin (b2SimplifyProgram (b2SubcubeInMap U bg) P).size,
        (∀ a, ((b2SimplifyProgram (b2SubcubeInMap U bg) P).program.lines u).left = .input a → a ∈ U) ∧
        (∀ a, ((b2SimplifyProgram (b2SubcubeInMap U bg) P).program.lines u).right = .input a → a ∈ U))
  | 0, .empty => by
      refine ⟨fun w neg a h => ?_, fun u => Fin.elim0 u⟩
      cases w with
      | gate u => exact Fin.elim0 u
      | input k =>
          simp only [b2SimplifyProgram, b2SimplifyProgramOv, b2SubcubeInMap] at h
          split_ifs at h with hk
          cases h; exact hk
  | g + 1, .gate prev line => by
      obtain ⟨ih_env, ih_lines⟩ := b2SimplifyProgram_subcube_inputs_in_U U bg prev
      simp only [b2SimplifyProgram] at ih_env ih_lines ⊢
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv (b2SubcubeInMap U bg) (fun _ => none) prev
      dsimp only
      cases hsim : b2SimplifyGate prevS.env line with
      | elim val =>
          dsimp only
          have hval : ∀ neg a, val = .wire neg (.input a) → a ∈ U := by
            unfold b2SimplifyGate at hsim
            cases hl : prevS.env line.left with
            | const c₁ =>
                cases hr : prevS.env line.right with
                | const c₂ => simp [hl, hr] at hsim; subst hsim; intro _ _ h; cases h
                | wire neg₂ w₂ =>
                    simp [hl, hr] at hsim; subst hsim
                    exact b2SymUnary_inputs_in_U U _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
            | wire neg₁ w₁ =>
                cases hr : prevS.env line.right with
                | const c₂ =>
                    simp [hl, hr] at hsim; subst hsim
                    exact b2SymUnary_inputs_in_U U _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                | wire neg₂ w₂ =>
                    simp only [hl, hr] at hsim
                    split_ifs at hsim
                    · injection hsim with hval; subst hval
                      exact b2SymUnary_inputs_in_U U _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                    · injection hsim with hval; subst hval
                      exact b2SymUnary_inputs_in_U U _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                    · injection hsim with hval; subst hval
                      exact b2SymUnary_inputs_in_U U _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
          refine ⟨fun w neg a hw => ?_, ih_lines⟩
          cases w with
          | input i => exact ih_env (.input i) neg a (by simpa [b2WireLastCases] using hw)
          | gate u =>
              cases u using Fin.lastCases with
              | last => exact hval neg a (by simpa [b2WireLastCases] using hw)
              | cast u' => exact ih_env (.gate u') neg a (by simpa [b2WireLastCases] using hw)
      | keep line' =>
          dsimp only
          have hline' : (∀ a, line'.left = .input a → a ∈ U) ∧
              (∀ a, line'.right = .input a → a ∈ U) := by
            unfold b2SimplifyGate at hsim
            cases hl : prevS.env line.left with
            | const c₁ => cases hr : prevS.env line.right <;> simp [hl, hr] at hsim
            | wire neg₁ w₁ =>
                cases hr : prevS.env line.right with
                | const c₂ => simp [hl, hr] at hsim
                | wire neg₂ w₂ =>
                    simp only [hl, hr] at hsim
                    split_ifs at hsim
                    injection hsim with hk; subst hk
                    exact ⟨fun a ha => ih_env line.left neg₁ a (by dsimp only at ha; rw [hl, ha]),
                           fun a ha => ih_env line.right neg₂ a (by dsimp only at ha; rw [hr, ha])⟩
          refine ⟨fun w neg a hw => ?_, fun u => ?_⟩
          · cases w with
            | input i =>
                have hw' : (prevS.env (.input i)).castSucc = .wire neg (.input a) := by
                  simpa [b2WireLastCases] using hw
                cases hprev : prevS.env (.input i) with
                | const _ => rw [hprev] at hw'; cases hw'
                | wire n₀ w₀ =>
                    rw [hprev] at hw'
                    cases w₀ with
                    | gate _ => cases hw'
                    | input a₀ =>
                        simp [B2SymWire.castSucc, B2Wire.castSucc] at hw'
                        exact ih_env (.input i) n₀ a (by rw [hprev, hw'.2])
            | gate u =>
                cases u using Fin.lastCases with
                | last => simp [b2WireLastCases] at hw
                | cast u' =>
                    have hw' : (prevS.env (.gate u')).castSucc = .wire neg (.input a) := by
                      simpa [b2WireLastCases] using hw
                    cases hprev : prevS.env (.gate u') with
                    | const _ => rw [hprev] at hw'; cases hw'
                    | wire n₀ w₀ =>
                        rw [hprev] at hw'
                        cases w₀ with
                        | gate _ => cases hw'
                        | input a₀ =>
                            simp [B2SymWire.castSucc, B2Wire.castSucc] at hw'
                            exact ih_env (.gate u') n₀ a (by rw [hprev, hw'.2])
          · cases u using Fin.lastCases with
            | last =>
                simp only [B2Program.lines_gate_last, B2Gate.mapWires]
                refine ⟨fun a ha => ?_, fun a ha => ?_⟩
                · cases hL : line'.left with
                  | gate _ => rw [hL] at ha; cases ha
                  | input a₀ =>
                      rw [hL, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                      exact hline'.1 a₀ hL
                · cases hR : line'.right with
                  | gate _ => rw [hR] at ha; cases ha
                  | input a₀ =>
                      rw [hR, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                      exact hline'.2 a₀ hR
            | cast u' =>
                simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                refine ⟨fun a ha => ?_, fun a ha => ?_⟩
                · cases hL : (prevS.program.lines u').left with
                  | gate _ => rw [hL] at ha; cases ha
                  | input a₀ =>
                      rw [hL, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                      exact (ih_lines u').1 a₀ hL
                · cases hR : (prevS.program.lines u').right with
                  | gate _ => rw [hR] at ha; cases ha
                  | input a₀ =>
                      rw [hR, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                      exact (ih_lines u').2 a₀ hR

private lemma b2Wire_castSucc_inj_46 {n g : ℕ} {w₁ w₂ : B2Wire n g}
    (h : w₁.castSucc = w₂.castSucc) : w₁ = w₂ := by
  cases w₁ <;> cases w₂ <;> simp_all [B2Wire.castSucc]

/-- Any gate `u` with `left = right` OR `isEssentialB2Op op = false` is ALWAYS eliminated by
`b2SimplifyProgram inMap P`! -/
private lemma b2SimplifyProgram_elim_of_dup_or_nonessential {n n' : ℕ}
    (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g),
      ((P.lines u).left = (P.lines u).right ∨ isEssentialB2Op (P.lines u).op = false) →
      u ∈ (b2SimplifyProgram inMap P).eliminated
  | 0, .empty, u, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, hbad => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hbad
          have hbad' : line.left = line.right ∨ isEssentialB2Op line.op = false :=
            hbad.imp b2Wire_castSucc_inj_46 id
          simp only [b2SimplifyProgram]
          rw [b2SimplifyProgramOv]; dsimp only
          set prevS := b2SimplifyProgramOv inMap (fun _ => none) prev
          have helim : ∃ val, b2SimplifyGate prevS.env line = .elim val := by
            unfold b2SimplifyGate
            rcases hbad' with hdup | hne
            · rw [hdup]
              cases prevS.env line.right with
              | const c => exact ⟨_, rfl⟩
              | wire neg w => simp
            · cases prevS.env line.left with
              | const c₁ => cases prevS.env line.right <;> exact ⟨_, rfl⟩
              | wire neg₁ w₁ =>
                  cases prevS.env line.right with
                  | const c₂ => exact ⟨_, rfl⟩
                  | wire neg₂ w₂ =>
                      by_cases hw : w₁ = w₂
                      · simp [hw]
                      · dsimp only
                        simp only [hw, ↓reduceIte]
                        have hfl : isEssentialB2Op (line.op.flipInputs neg₁ neg₂) = false := by
                          rw [isEssentialB2Op_flipInputs]; exact hne
                        generalize line.op.flipInputs neg₁ neg₂ = op' at hfl ⊢
                        unfold isEssentialB2Op at hfl
                        cases h00 : op' false false <;> cases h01 : op' false true <;>
                          cases h10 : op' true false <;> cases h11 : op' true true <;>
                          simp_all
          obtain ⟨val, hsg⟩ := helim
          rw [hsg]
          exact Finset.mem_insert_self _ _
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hbad
          have hbad' : (prev.lines u').left = (prev.lines u').right ∨
              isEssentialB2Op (prev.lines u').op = false :=
            hbad.imp b2Wire_castSucc_inj_46 id
          have ih := b2SimplifyProgram_elim_of_dup_or_nonessential inMap prev u' hbad'
          simp only [b2SimplifyProgram] at ih ⊢
          rw [b2SimplifyProgramOv]; dsimp only
          cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun _ => none) prev).env line with
          | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', ih, rfl⟩)
          | keep _ => exact Finset.mem_map.mpr ⟨u', ih, rfl⟩

/-- Wire rank (`0` for primary inputs, `u.val + 1` for gates) so `b2WireLt w u` implies
`wireRank46 w < wireRank46 (.gate u)`! -/
private def wireRank46 {n s : ℕ} : B2Wire n s → ℕ
  | .input _ => 0
  | .gate u => u.val + 1

private lemma wireRank46_lt_gate {n s : ℕ} (w : B2Wire n s) (u : Fin s) (h : b2WireLt w u) :
    wireRank46 w < wireRank46 (B2Wire.gate (n := n) u) := by
  cases w with
  | input _ => simp [wireRank46]
  | gate v => change v.val + 1 < u.val + 1; exact Nat.add_lt_add_right h 1

private def progWireRankSum {n s : ℕ} (P : B2Program n s) : ℕ :=
  ∑ u : Fin s, (wireRank46 (P.lines u).left + wireRank46 (P.lines u).right)

/-- In-place dead-gate zeroing (`b2_kill_dead_gate_in_place`): if gate `d : Fin s` has NO readers in `P`,
we can overwrite `d` in-place with `⟨fun _ _ => false, .input i₀, .input i₀⟩` without changing `s`,
without increasing `linearGateCount`, and while preserving `trace z w` for EVERY wire `w ≠ .gate d`! -/
private lemma b2_kill_dead_gate_in_place {n s : ℕ} (P : B2Program n s) (d : Fin s) (i₀ : Fin n)
    (hdead : ∀ v : Fin s, (P.lines v).left ≠ .gate d ∧ (P.lines v).right ≠ .gate d) :
    ∃ Q : B2Program n s,
      Q.lines d = ⟨fun _ _ => false, .input i₀, .input i₀⟩ ∧
      (∀ v : Fin s, v ≠ d → Q.lines v = P.lines v) ∧
      Q.linearGateCount ≤ P.linearGateCount ∧
      (∀ (z : Fin n → Bool) (w : B2Wire n s), w ≠ .gate d → Q.trace z w = P.trace z w) := by
  obtain ⟨Q, _, hQd, hQne, hQlin, _⟩ :=
    b2_exists_replaceGate_on (fun _ => False) P d (fun _ _ => false) (.input i₀) (.input i₀)
      trivial trivial (fun _ h => False.elim h)
  have hnotlin : isLinearB2Op (fun _ _ => false) = false := rfl
  simp only [hnotlin, Bool.false_eq_true, ↓reduceIte, add_zero] at hQlin
  refine ⟨Q, hQd, hQne, by omega, fun z => ?_⟩
  have hgate_eq : ∀ idx : ℕ, ∀ (hidx : idx < s), (⟨idx, hidx⟩ : Fin s) ≠ d →
      Q.eval z ⟨idx, hidx⟩ = P.eval z ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx hne
        let v : Fin s := ⟨idx, hidx⟩
        rw [Q.eval_eq_lines z v, P.eval_eq_lines z v, hQne v hne]
        have hL : Q.trace z (P.lines v).left = P.trace z (P.lines v).left := by
          have hlt := P.lines_left_lt v
          cases hl : (P.lines v).left with
          | input _ => rfl
          | gate u =>
              rw [hl] at hlt
              have hud : u ≠ d := fun h => (hdead v).1 (hl.trans (congrArg B2Wire.gate h))
              exact ih u.val hlt u.isLt hud
        have hR : Q.trace z (P.lines v).right = P.trace z (P.lines v).right := by
          have hlt := P.lines_right_lt v
          cases hr : (P.lines v).right with
          | input _ => rfl
          | gate u =>
              rw [hr] at hlt
              have hud : u ≠ d := fun h => (hdead v).2 (hr.trans (congrArg B2Wire.gate h))
              exact ih u.val hlt u.isLt hud
        rw [hL, hR]
  intro w hw
  cases w with
  | input _ => rfl
  | gate u =>
      have hud : u ≠ d := fun h => hw (congrArg B2Wire.gate h)
      exact hgate_eq u.val u.isLt hud

/-! ### 2.4 Bipartite Double-Counting Inequalities on 2-Variable `b2SimplifyProgram` -/

private def isSymConst {n k : ℕ} : B2SymWire n k → Bool
  | .const _ => true
  | .wire _ _ => false

private lemma isSymConst_eq_true_iff {n k : ℕ} (sw : B2SymWire n k) :
    isSymConst sw = true ↔ ∃ c : Bool, sw = .const c := by
  cases sw <;> simp [isSymConst]

private lemma b2SimplifyProgram_const_mem_eliminated {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g) (c : Bool),
      (b2SimplifyProgram inMap P).env (.gate u) = .const c →
      u ∈ (b2SimplifyProgram inMap P).eliminated
  | 0, .empty, u, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, c, hc => by
      cases u using Fin.lastCases with
      | last =>
          simp only [b2SimplifyProgram] at hc ⊢
          cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun _ => none) prev).env line with
          | elim val =>
              rw [b2SimplifyProgramOv]; dsimp only; rw [hsg]
              exact Finset.mem_insert_self _ _
          | keep line' =>
              exact absurd hc
                (b2SimplifyProgramOv_env_last_keep_ne_const inMap (fun _ => none) prev line rfl hsg c)
      | cast u' =>
          simp only [b2SimplifyProgram] at hc ⊢
          have hc' := (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (.gate u') c).mp hc
          have ih := b2SimplifyProgram_const_mem_eliminated inMap prev u' c hc'
          simp only [b2SimplifyProgram] at ih
          rw [b2SimplifyProgramOv]; dsimp only
          cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun _ => none) prev).env line with
          | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', ih, rfl⟩)
          | keep _ => exact Finset.mem_map.mpr ⟨u', ih, rfl⟩

private lemma b2SimplifyProgram_fixTwo_input_const_iff {x y : Fin 521} (hxy : x ≠ y)
    (a b : Bool) :
    ∀ {g : ℕ} (P : B2Program 521 g) (k : Fin 521),
      isSymConst ((b2SimplifyProgram (b2FixTwoInMap x a y b) P).env (.input k)) = true ↔
        (k = x ∨ k = y)
  | 0, .empty, k => by
      simp only [b2SimplifyProgram, b2SimplifyProgramOv, b2FixTwoInMap]
      by_cases hkx : k = x
      · subst hkx; simp [isSymConst]
      · by_cases hky : k = y
        · subst hky; simp [hkx, isSymConst]
        · simp [hkx, hky, isSymConst]
  | g + 1, .gate prev line, k => by
      rw [isSymConst_eq_true_iff]
      simp only [b2SimplifyProgram]
      have hiff : ∀ c : Bool,
          (b2SimplifyProgramOv (b2FixTwoInMap x a y b) (fun _ => none) (prev.gate line)).env (.input k) = .const c ↔
          (b2SimplifyProgramOv (b2FixTwoInMap x a y b) (fun _ => none) prev).env (.input k) = .const c :=
        fun c => b2SimplifyProgramOv_env_const_gate (b2FixTwoInMap x a y b) (fun _ => none) prev line (.input k) c
      simp_rw [hiff]
      rw [← isSymConst_eq_true_iff]
      exact b2SimplifyProgram_fixTwo_input_const_iff hxy a b prev k

/-- **Bipartite Double-Counting Theorem (Inequalities I & II) on 2-Variable `b2SimplifyProgram`:**
Under `(x := a, y := b)` where `g₀` reads `(.input x, .input y)` and resolves to `.const cg₀`,
with `x, y, g₀` each read in `Finset.univ.erase g₀`, no dead non-output gates, and non-constant output:
- **Inequality I:** `1 + E_const.card + W_dead.card ≤ S.eliminated.card`
- **Inequality II:** `4 + B.card + F ≤ S.eliminated.card`! -/
private lemma b2_two_var_double_count {s : ℕ} (P : B2Program 521 s) (outW : B2Wire 521 s)
    (hno_dead : ∀ u : Fin s, outW = .gate u ∨
      ∃ v : Fin s, (P.lines v).left = .gate u ∨ (P.lines v).right = .gate u)
    (g₀ : Fin s) (x y : Fin 521) (hxy : x ≠ y)
    (hg₀_l : (P.lines g₀).left = .input x) (hg₀_r : (P.lines g₀).right = .input y)
    (a b cg₀ : Bool)
    (hg₀_const : (b2SimplifyProgram (b2FixTwoInMap x a y b) P).env (.gate g₀) = .const cg₀)
    (hout_nonconst : isSymConst ((b2SimplifyProgram (b2FixTwoInMap x a y b) P).env outW) = false)
    (hx_read : ∃ u : Fin s, u ≠ g₀ ∧ ((P.lines u).left = .input x ∨ (P.lines u).right = .input x))
    (hy_read : ∃ u : Fin s, u ≠ g₀ ∧ ((P.lines u).left = .input y ∨ (P.lines u).right = .input y))
    (hg₀_read : ∃ u : Fin s, u ≠ g₀ ∧ ((P.lines u).left = .gate g₀ ∨ (P.lines u).right = .gate g₀)) :
    let S := b2SimplifyProgram (b2FixTwoInMap x a y b) P
    let E : Finset (Fin s) := S.eliminated.erase g₀
    let E_const : Finset (Fin s) := E.filter fun u => isSymConst (S.env (.gate u)) = true
    let W_const : Finset (B2Wire 521 s) :=
      ({.input x, .input y, .gate g₀} : Finset (B2Wire 521 s)) ∪ E_const.image B2Wire.gate
    let readersRest : B2Wire 521 s → Finset (Fin s) := fun w =>
      (Finset.univ.erase g₀).filter fun u => (P.lines u).left = w ∨ (P.lines u).right = w
    let W_dead : Finset (B2Wire 521 s) :=
      W_const.filter fun w => (readersRest w ∩ E_const) = ∅
    let constIns : Fin s → Finset (B2Wire 521 s) := fun u =>
      ({(P.lines u).left, (P.lines u).right} : Finset (B2Wire 521 s)).filter fun w => w ∈ W_const
    let B : Finset (Fin s) := E_const.filter fun u => (constIns u).card ≤ 1
    let F : ℕ := ∑ w ∈ W_const, ((readersRest w).card - 1)
    (1 + E_const.card + W_dead.card ≤ S.eliminated.card) ∧
    (4 + B.card + F ≤ S.eliminated.card) := by
  intro S E E_const W_const readersRest W_dead constIns B F
  have hg₀_elim : g₀ ∈ S.eliminated :=
    b2SimplifyProgram_const_mem_eliminated (b2FixTwoInMap x a y b) P g₀ cg₀ hg₀_const
  let E_lit : Finset (Fin s) := E.filter fun u => isSymConst (S.env (.gate u)) = false
  have hE_part : E.card = E_const.card + E_lit.card := by
    have h := Finset.card_filter_add_card_filter_not (s := E) (fun u => isSymConst (S.env (.gate u)) = true)
    have hnot : (E.filter fun u => ¬ isSymConst (S.env (.gate u)) = true) = E_lit := by
      ext u; simp [E_lit]
    rw [hnot] at h; exact h.symm
  have hSelim_card : S.eliminated.card = 1 + E_const.card + E_lit.card := by
    have h1 := Finset.card_erase_add_one hg₀_elim
    change E.card + 1 = S.eliminated.card at h1
    omega
  -- `W_const` is EXACTLY `{w | isSymConst (S.env w) = true}` and has cardinality `3 + E_const.card`!
  have hW_iff : ∀ w : B2Wire 521 s, w ∈ W_const ↔ isSymConst (S.env w) = true := by
    intro w
    cases w with
    | input k =>
        rw [b2SimplifyProgram_fixTwo_input_const_iff hxy a b P k]
        simp [W_const]
    | gate u =>
        simp only [W_const, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          B2Wire.gate.injEq, reduceCtorEq, false_or, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨v, hv, hvu⟩)
          · rw [hg₀_const]; rfl
          · subst hvu; exact (Finset.mem_filter.mp hv).2
        · intro hc
          by_cases hug : u = g₀
          · exact Or.inl hug
          · right
            obtain ⟨c, hcu⟩ := (isSymConst_eq_true_iff _).mp hc
            have hu_el := b2SimplifyProgram_const_mem_eliminated _ P u c hcu
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hug, hu_el⟩, hc⟩, rfl⟩
  have hW_card : W_const.card = 3 + E_const.card := by
    have hdisj : Disjoint ({.input x, .input y, .gate g₀} : Finset (B2Wire 521 s))
        (E_const.image B2Wire.gate) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw2 with ⟨u, hu, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, B2Wire.gate.injEq,
        false_or] at hw1
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1 hw1
    rw [Finset.card_union_of_disjoint hdisj]
    have h3 : ({.input x, .input y, .gate g₀} : Finset (B2Wire 521 s)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy]),
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    have himg : (E_const.image (B2Wire.gate (n := 521))).card = E_const.card :=
      Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)
    rw [h3, himg]
  -- Every `w ∈ W_const` has `readersRest w ⊆ E` and `1 ≤ (readersRest w).card`!
  have hread_sub_E : ∀ w ∈ W_const, readersRest w ⊆ E := by
    intro w hw u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_er, hlr⟩
    obtain ⟨cw, hcw⟩ := (isSymConst_eq_true_iff _).mp ((hW_iff w).mp hw)
    have hu_el : u ∈ S.eliminated :=
      b2SimplifyProgramOv_elim_of_const_arg (b2FixTwoInMap x a y b) (fun _ => none) P u cw
        (by rcases hlr with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hcw)
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu_er).1, hu_el⟩
  have hread_pos : ∀ w ∈ W_const, 1 ≤ (readersRest w).card := by
    intro w hw
    simp only [W_const, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image] at hw
    rcases hw with (rfl | rfl | rfl) | ⟨u, hu, rfl⟩
    · obtain ⟨u, hu_ne, hru⟩ := hx_read
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩, hru⟩⟩
    · obtain ⟨u, hu_ne, hru⟩ := hy_read
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩, hru⟩⟩
    · obtain ⟨u, hu_ne, hru⟩ := hg₀_read
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩, hru⟩⟩
    · have hu_not_out : outW ≠ .gate u := by
        intro ho
        have hc := (Finset.mem_filter.mp hu).2
        rw [← ho, hout_nonconst] at hc; cases hc
      rcases hno_dead u with ho | ⟨v, hrv⟩
      · exact absurd ho hu_not_out
      · have hvg₀ : v ≠ g₀ := by
          rintro rfl
          rw [hg₀_l, hg₀_r] at hrv
          rcases hrv with h | h <;> cases h
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvg₀, Finset.mem_univ _⟩, hrv⟩⟩
  -- Key Lemma: every `e ∈ E_lit` reads AT MOST `1` wire in `W_const` (`(constIns e).card ≤ 1`)!
  have hElit_le1 : ∀ e ∈ E_lit, (constIns e).card ≤ 1 := by
    intro e he
    by_contra hgt
    have h2 : 2 ≤ (constIns e).card := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp (by omega : 1 < (constIns e).card)
    have h1p := Finset.mem_filter.mp hw₁
    have h2p := Finset.mem_filter.mp hw₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1p h2p
    have hl_in : (P.lines e).left ∈ W_const := by
      rcases h1p.1 with h1l | h1r
      · exact h1l ▸ h1p.2
      · rcases h2p.1 with h2l | h2r
        · exact h2l ▸ h2p.2
        · exact absurd (h1r.trans h2r.symm) hwne
    have hr_in : (P.lines e).right ∈ W_const := by
      rcases h1p.1 with h1l | h1r
      · rcases h2p.1 with h2l | h2r
        · exact absurd (h1l.trans h2l.symm) hwne
        · exact h2r ▸ h2p.2
      · exact h1r ▸ h1p.2
    obtain ⟨c₁, hc₁⟩ := (isSymConst_eq_true_iff _).mp ((hW_iff _).mp hl_in)
    obtain ⟨c₂, hc₂⟩ := (isSymConst_eq_true_iff _).mp ((hW_iff _).mp hr_in)
    obtain ⟨ce, _, hce⟩ :=
      b2SimplifyProgramOv_const_of_both_const (b2FixTwoInMap x a y b) (fun _ => none) P e c₁ c₂ hc₁ hc₂
    have hnc := (Finset.mem_filter.mp he).2
    change isSymConst ((b2SimplifyProgramOv _ _ P).env (.gate e)) = false at hnc
    rw [hce] at hnc; cases hnc
  -- **Inequality I (`W_dead.card ≤ E_lit.card` by injection `w ↦ reader(w) ∈ E_lit`):**
  have hineq1 : 1 + E_const.card + W_dead.card ≤ S.eliminated.card := by
    have hex_el : ∀ w ∈ W_dead, ∃ e ∈ E_lit, (P.lines e).left = w ∨ (P.lines e).right = w := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwW, hempty⟩
      obtain ⟨e, he_read⟩ := Finset.card_pos.mp (hread_pos w hwW)
      have heE : e ∈ E := hread_sub_E w hwW he_read
      have he_not_c : isSymConst (S.env (.gate e)) = false := by
        cases hsc : isSymConst (S.env (.gate e))
        · rfl
        · exfalso
          have hm : e ∈ readersRest w ∩ E_const :=
            Finset.mem_inter.mpr ⟨he_read, Finset.mem_filter.mpr ⟨heE, hsc⟩⟩
          rw [hempty] at hm; exact Finset.notMem_empty e hm
      exact ⟨e, Finset.mem_filter.mpr ⟨heE, he_not_c⟩, (Finset.mem_filter.mp he_read).2⟩
    let pickE : B2Wire 521 s → Fin s := fun w =>
      if hw : w ∈ W_dead then Classical.choose (hex_el w hw) else g₀
    have hWdead_le : W_dead.card ≤ E_lit.card := by
      refine Finset.card_le_card_of_injOn pickE (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
      · have hw' : w ∈ W_dead := hw
        simp only [pickE, hw', ↓reduceDIte]
        exact (Classical.choose_spec (hex_el w hw')).1
      · have hw₁' : w₁ ∈ W_dead := hw₁
        have hw₂' : w₂ ∈ W_dead := hw₂
        simp only [pickE, hw₁', hw₂', ↓reduceDIte] at heq
        set e := Classical.choose (hex_el w₁ hw₁')
        have he_lit : e ∈ E_lit := (Classical.choose_spec (hex_el w₁ hw₁')).1
        have hr1 : (P.lines e).left = w₁ ∨ (P.lines e).right = w₁ :=
          (Classical.choose_spec (hex_el w₁ hw₁')).2
        have hr2 : (P.lines e).left = w₂ ∨ (P.lines e).right = w₂ := by
          have h2 := (Classical.choose_spec (hex_el w₂ hw₂')).2
          rwa [← heq] at h2
        have hm1 : w₁ ∈ constIns e := Finset.mem_filter.mpr
          ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hr1.imp Eq.symm Eq.symm,
           (Finset.mem_filter.mp hw₁').1⟩
        have hm2 : w₂ ∈ constIns e := Finset.mem_filter.mpr
          ⟨by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hr2.imp Eq.symm Eq.symm,
           (Finset.mem_filter.mp hw₂').1⟩
        exact Finset.card_le_one.mp (hElit_le1 e he_lit) w₁ hm1 w₂ hm2
    omega
  -- **Inequality II (`4 + B.card + F ≤ S.eliminated.card` by double counting `W_const × E`):**
  have hineq2 : 4 + B.card + F ≤ S.eliminated.card := by
    have hsum_lhs : (∑ w ∈ W_const, (readersRest w).card) = 3 + E_const.card + F := by
      have h1 : ∀ w ∈ W_const, (readersRest w).card = 1 + ((readersRest w).card - 1) :=
        fun w hw => by have := hread_pos w hw; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, hW_card]
    have hdouble : (∑ w ∈ W_const, (readersRest w).card) = ∑ u ∈ E, (constIns u).card := by
      have hL : ∀ w ∈ W_const, (readersRest w).card =
          ∑ u ∈ E, if ((P.lines u).left = w ∨ (P.lines u).right = w) then 1 else 0 := by
        intro w hw
        rw [← Finset.card_filter]
        refine congrArg Finset.card ?_
        ext u; simp only [Finset.mem_filter]
        constructor
        · intro hu; exact ⟨hread_sub_E w hw hu, (Finset.mem_filter.mp hu).2⟩
        · rintro ⟨huE, hlr⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp huE).1, Finset.mem_univ _⟩, hlr⟩
      have hR : ∀ u ∈ E, (constIns u).card =
          ∑ w ∈ W_const, if ((P.lines u).left = w ∨ (P.lines u).right = w) then 1 else 0 := by
        intro u _
        rw [← Finset.card_filter]
        refine congrArg Finset.card ?_
        ext w; simp only [constIns, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hwW⟩ <;> [exact ⟨hwW, Or.inl rfl⟩; exact ⟨hwW, Or.inr rfl⟩]
        · rintro ⟨hwW, h | h⟩ <;> [exact ⟨Or.inl h.symm, hwW⟩; exact ⟨Or.inr h.symm, hwW⟩]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm, ← Finset.sum_congr rfl hR]
    have hdisj_ec_el : Disjoint E_const E_lit :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hunion_E : E = E_const ∪ E_lit := by
      ext u; simp only [Finset.mem_union, E_const, E_lit, Finset.mem_filter]
      cases isSymConst (S.env (.gate u)) <;> simp
    have hsum_el : (∑ u ∈ E_lit, (constIns u).card) ≤ E_lit.card := by
      calc (∑ u ∈ E_lit, (constIns u).card) ≤ ∑ _u ∈ E_lit, 1 := Finset.sum_le_sum hElit_le1
        _ = E_lit.card := by simp
    have hB_sub : B ⊆ E_const := Finset.filter_subset _ _
    have hB_le : B.card ≤ E_const.card := Finset.card_le_card hB_sub
    have hsum_ec : (∑ u ∈ E_const, (constIns u).card) + B.card ≤ 2 * E_const.card := by
      rw [← Finset.sum_filter_add_sum_filter_not E_const (fun u => (constIns u).card ≤ 1)]
      have h1 : (∑ u ∈ B, (constIns u).card) ≤ B.card := by
        calc (∑ u ∈ B, (constIns u).card)
            ≤ ∑ _u ∈ B, 1 := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
          _ = B.card := by simp
      have h2 : (∑ u ∈ E_const.filter (fun u => ¬ (constIns u).card ≤ 1), (constIns u).card) ≤
          2 * (E_const.filter (fun u => ¬ (constIns u).card ≤ 1)).card := by
        calc (∑ u ∈ E_const.filter (fun u => ¬ (constIns u).card ≤ 1), (constIns u).card)
            ≤ ∑ _u ∈ E_const.filter (fun u => ¬ (constIns u).card ≤ 1), 2 := by
              refine Finset.sum_le_sum fun u _ => ?_
              exact (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)
          _ = 2 * (E_const.filter (fun u => ¬ (constIns u).card ≤ 1)).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hpart_B := Finset.card_filter_add_card_filter_not (s := E_const) (fun u => (constIns u).card ≤ 1)
      change B.card + (E_const.filter (fun u => ¬ (constIns u).card ≤ 1)).card = E_const.card at hpart_B
      change (∑ u ∈ B, (constIns u).card) + _ + B.card ≤ _
      omega
    have hsum_E : (∑ u ∈ E, (constIns u).card) =
        (∑ u ∈ E_const, (constIns u).card) + (∑ u ∈ E_lit, (constIns u).card) := by
      conv_lhs => rw [hunion_E]
      exact Finset.sum_union hdisj_ec_el
    omega
  exact ⟨hineq1, hineq2⟩

/-! ### 2.5 The `3.5`-Gates/Step All-AND Induction Engine Down to `285` -/

private def b2FixOneInMap46 (x : Fin 521) (a : Bool) : Fin 521 → B2SymWire 521 0 :=
  fun k => if k = x then .const a else .wire false (.input k)

private lemma b2FixOneInMap46_self (x : Fin 521) (a : Bool) :
    b2FixOneInMap46 x a x = .const a := by simp [b2FixOneInMap46]

private lemma b2FixOneInMap46_eval (x : Fin 521) (a : Bool) (z : Fin 521 → Bool) (hzx : z x = a) :
    (fun k => (b2FixOneInMap46 x a k).eval .empty z) = z := by
  funext k; unfold b2FixOneInMap46
  by_cases hkx : k = x
  · subst hkx; simp [B2SymWire.eval, hzx]
  · simp [hkx, B2SymWire.eval]

private lemma b2_fixOne_const_46 {s : ℕ} (x : Fin 521) (a : Bool) (P : B2Program 521 s) :
    (b2SimplifyProgram (b2FixOneInMap46 x a) P).env (.input x) = .const a :=
  b2SimplifyProgramOv_env_input_const (b2FixOneInMap46 x a) x a
    (b2FixOneInMap46_self x a) (fun _ => none) P

private lemma b2_elim_of_const_wire_46 {s : ℕ} (inMap : Fin 521 → B2SymWire 521 0)
    (P : B2Program 521 s) (u : Fin s) (w : B2Wire 521 s) (c : Bool)
    (hr : (P.lines u).left = w ∨ (P.lines u).right = w)
    (hc : (b2SimplifyProgram inMap P).env w = .const c) :
    u ∈ (b2SimplifyProgram inMap P).eliminated :=
  b2SimplifyProgramOv_elim_of_const_arg inMap (fun _ => none) P u c
    (by rcases hr with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hc)

private lemma b2_const_ctrl_left_46 {s : ℕ} (inMap : Fin 521 → B2SymWire 521 0)
    (P : B2Program 521 s) (u : Fin s) (w : B2Wire 521 s) (c maj : Bool)
    (hl : (P.lines u).left = w) (hctrl : ∀ b, (P.lines u).op c b = maj)
    (hc : (b2SimplifyProgram inMap P).env w = .const c) :
    u ∈ (b2SimplifyProgram inMap P).eliminated ∧
    (b2SimplifyProgram inMap P).env (.gate u) = .const maj :=
  b2SimplifyProgramOv_const_of_controlling_left inMap (fun _ => none) P u c maj rfl hctrl
    (by rw [hl]; exact hc)

private lemma b2_const_ctrl_right_46 {s : ℕ} (inMap : Fin 521 → B2SymWire 521 0)
    (P : B2Program 521 s) (u : Fin s) (w : B2Wire 521 s) (c maj : Bool)
    (hr : (P.lines u).right = w) (hctrl : ∀ a, (P.lines u).op a c = maj)
    (hc : (b2SimplifyProgram inMap P).env w = .const c) :
    u ∈ (b2SimplifyProgram inMap P).eliminated ∧
    (b2SimplifyProgram inMap P).env (.gate u) = .const maj :=
  b2SimplifyProgramOv_const_of_controlling_right inMap (fun _ => none) P u c maj rfl hctrl
    (by rw [hr]; exact hc)

private lemma b2_const_both_46 {s : ℕ} (inMap : Fin 521 → B2SymWire 521 0)
    (P : B2Program 521 s) (u : Fin s) (c₁ c₂ : Bool)
    (hL : (b2SimplifyProgram inMap P).env (P.lines u).left = .const c₁)
    (hR : (b2SimplifyProgram inMap P).env (P.lines u).right = .const c₂) :
    ∃ cu : Bool, cu = (P.lines u).op c₁ c₂ ∧
      (b2SimplifyProgram inMap P).env (.gate u) = .const cu := by
  unfold b2SimplifyProgram at hL hR ⊢
  obtain ⟨cu, _, hcu⟩ := b2SimplifyProgramOv_const_of_both_const inMap (fun _ => none) P u c₁ c₂ hL hR
  refine ⟨cu, ?_, hcu⟩
  let z0 : Fin 521 → Bool := fun _ => false
  have hsU := b2SimplifyProgramOv_sound inMap (fun _ => none) P z0 (fun _ _ h => by cases h) (.gate u)
  have hsL := b2SimplifyProgramOv_sound inMap (fun _ => none) P z0 (fun _ _ h => by cases h) (P.lines u).left
  have hsR := b2SimplifyProgramOv_sound inMap (fun _ => none) P z0 (fun _ _ h => by cases h) (P.lines u).right
  rw [hcu, B2SymWire.eval, B2Program.trace_gate, P.eval_eq_lines] at hsU
  rw [hL, B2SymWire.eval] at hsL
  rw [hR, B2SymWire.eval] at hsR
  rw [hsU, ← hsL, ← hsR]

private lemma two_le_card_of_mem_46 {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 2 ≤ S.card := by
  have hsub : ({a, b} : Finset α) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hle; exact hle

private lemma three_le_card_of_mem_46 {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at hle
  exact hle

private lemma four_le_card_of_mem_46 {α : Type*} [DecidableEq α] {S : Finset α} {a b c d : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    4 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset α) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd] at hle
  exact hle

private lemma andType_swap_46 {op : B2Op} (h : isAndTypeB2Op op = true) :
    isAndTypeB2Op (fun a b => op b a) = true := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h ⊢
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp_all

private lemma andType_xor_out_46 {op : B2Op} (h : isAndTypeB2Op op = true) (neg : Bool) :
    isAndTypeB2Op (fun a b => xor neg (op a b)) = true := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h ⊢
  cases neg <;> cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp_all

private def otherWire46 {n s : ℕ} (g : B2Gate n s) (w : B2Wire n s) : B2Wire n s :=
  if g.left = w then g.right else g.left

private lemma b2SimplifyProgram_right_const_of_left_nonctrl_46
    (inMap : Fin 521 → B2SymWire 521 0) :
    ∀ {g : ℕ} (P : B2Program 521 g) (u : Fin g) (c₁ c_u : Bool),
      (b2SimplifyProgram inMap P).env (P.lines u).left = .const c₁ →
      (b2SimplifyProgram inMap P).env (.gate u) = .const c_u →
      (P.lines u).op c₁ false ≠ (P.lines u).op c₁ true →
      ∃ c₂ : Bool, (b2SimplifyProgram inMap P).env (P.lines u).right = .const c₂
  | 0, .empty, u, _, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, c₁, c_u, hL, hU, hnc => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hL hnc ⊢
          simp only [b2SimplifyProgram] at hL hU ⊢
          have hL' : (b2SimplifyProgramOv inMap (fun _ => none) prev).env line.left = .const c₁ :=
            (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line line.left c₁).mp hL
          set prevS := b2SimplifyProgramOv inMap (fun _ => none) prev
          cases hR' : prevS.env line.right with
          | const c₂ =>
              exact ⟨c₂, (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line line.right c₂).mpr hR'⟩
          | wire neg₂ w₂ =>
              exfalso
              rw [b2SimplifyProgramOv] at hU; dsimp only at hU
              have hsg : b2SimplifyGate prevS.env line =
                  .elim (b2SymUnary (fun b => line.op c₁ (xor neg₂ b)) w₂) := by
                unfold b2SimplifyGate; simp [hL', hR']
              rw [hsg] at hU
              simp only [b2WireLastCases] at hU
              have hfn_ne : line.op c₁ (xor neg₂ false) ≠ line.op c₁ (xor neg₂ true) := by
                cases neg₂ <;> simp [hnc, hnc.symm]
              unfold b2SymUnary at hU
              cases hf0 : line.op c₁ (xor neg₂ false) <;> cases hf1 : line.op c₁ (xor neg₂ true) <;>
                simp_all
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hL hnc ⊢
          simp only [b2SimplifyProgram] at hL hU ⊢
          have hL' := (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (prev.lines u').left c₁).mp hL
          have hU' := (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (.gate u') c_u).mp hU
          obtain ⟨c₂, hc₂⟩ := b2SimplifyProgram_right_const_of_left_nonctrl_46 inMap prev u' c₁ c_u hL' hU' hnc
          exact ⟨c₂, (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (prev.lines u').right c₂).mpr hc₂⟩

private lemma b2SimplifyProgram_left_const_of_right_nonctrl_46
    (inMap : Fin 521 → B2SymWire 521 0) :
    ∀ {g : ℕ} (P : B2Program 521 g) (u : Fin g) (c₂ c_u : Bool),
      (b2SimplifyProgram inMap P).env (P.lines u).right = .const c₂ →
      (b2SimplifyProgram inMap P).env (.gate u) = .const c_u →
      (P.lines u).op false c₂ ≠ (P.lines u).op true c₂ →
      ∃ c₁ : Bool, (b2SimplifyProgram inMap P).env (P.lines u).left = .const c₁
  | 0, .empty, u, _, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, c₂, c_u, hR, hU, hnc => by
      cases u using Fin.lastCases with
      | last =>
          simp only [B2Program.lines_gate_last, B2Gate.mapWires] at hR hnc ⊢
          simp only [b2SimplifyProgram] at hR hU ⊢
          have hR' : (b2SimplifyProgramOv inMap (fun _ => none) prev).env line.right = .const c₂ :=
            (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line line.right c₂).mp hR
          set prevS := b2SimplifyProgramOv inMap (fun _ => none) prev
          cases hL' : prevS.env line.left with
          | const c₁ =>
              exact ⟨c₁, (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line line.left c₁).mpr hL'⟩
          | wire neg₁ w₁ =>
              exfalso
              rw [b2SimplifyProgramOv] at hU; dsimp only at hU
              have hsg : b2SimplifyGate prevS.env line =
                  .elim (b2SymUnary (fun a => line.op (xor neg₁ a) c₂) w₁) := by
                unfold b2SimplifyGate; simp [hL', hR']
              rw [hsg] at hU
              simp only [b2WireLastCases] at hU
              have hfn_ne : line.op (xor neg₁ false) c₂ ≠ line.op (xor neg₁ true) c₂ := by
                cases neg₁ <;> simp [hnc, hnc.symm]
              unfold b2SymUnary at hU
              cases hf0 : line.op (xor neg₁ false) c₂ <;> cases hf1 : line.op (xor neg₁ true) c₂ <;>
                simp_all
      | cast u' =>
          simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires] at hR hnc ⊢
          simp only [b2SimplifyProgram] at hR hU ⊢
          have hR' := (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (prev.lines u').right c₂).mp hR
          have hU' := (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (.gate u') c_u).mp hU
          obtain ⟨c₁, hc₁⟩ := b2SimplifyProgram_left_const_of_right_nonctrl_46 inMap prev u' c₂ c_u hR' hU' hnc
          exact ⟨c₁, (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (prev.lines u').left c₁).mpr hc₁⟩

/-- Port-independent specification of a normalized `AND`-type gate `u` reading wire `w`. -/
private structure AndPortSpec46 {s : ℕ} (P : B2Program 521 s) (u : Fin s) (w : B2Wire 521 s) where
  ctrlVal : Bool
  majVal : Bool
  passNeg : Bool
  ordOp : B2Op
  ordOp_and : isAndTypeB2Op ordOp = true
  other_ne : otherWire46 (P.lines u) w ≠ w
  other_lt : b2WireLt (otherWire46 (P.lines u) w) u
  ports_iff : ∀ w' : B2Wire 521 s,
    ((P.lines u).left = w' ∨ (P.lines u).right = w') ↔ (w' = w ∨ w' = otherWire46 (P.lines u) w)
  eval_ord : ∀ z : Fin 521 → Bool,
    P.eval z u = ordOp (P.trace z w) (P.trace z (otherWire46 (P.lines u) w))
  eval_ctrl : ∀ z : Fin 521 → Bool, P.trace z w = ctrlVal → P.eval z u = majVal
  eval_pass : ∀ z : Fin 521 → Bool, P.trace z w = !ctrlVal →
    P.eval z u = xor passNeg (P.trace z (otherWire46 (P.lines u) w))
  sym_ctrl_of_eq : ∀ (Q : B2Program 521 s), Q.lines u = P.lines u →
    ∀ (inMap : Fin 521 → B2SymWire 521 0),
    (b2SimplifyProgram inMap Q).env w = .const ctrlVal →
    u ∈ (b2SimplifyProgram inMap Q).eliminated ∧
    (b2SimplifyProgram inMap Q).env (.gate u) = .const majVal
  sym_nonctrl_other_const : ∀ (inMap : Fin 521 → B2SymWire 521 0),
    (b2SimplifyProgram inMap P).env w = .const (!ctrlVal) →
    isSymConst ((b2SimplifyProgram inMap P).env (.gate u)) = true →
    isSymConst ((b2SimplifyProgram inMap P).env (otherWire46 (P.lines u) w)) = true

private lemma AndPortSpec46.sym_ctrl {s : ℕ} {P : B2Program 521 s} {u : Fin s} {w : B2Wire 521 s}
    (sp : AndPortSpec46 P u w) (inMap : Fin 521 → B2SymWire 521 0)
    (hcw : (b2SimplifyProgram inMap P).env w = .const sp.ctrlVal) :
    u ∈ (b2SimplifyProgram inMap P).eliminated ∧
    (b2SimplifyProgram inMap P).env (.gate u) = .const sp.majVal :=
  sp.sym_ctrl_of_eq P rfl inMap hcw

private lemma b2_andGate_port_spec_46 {s : ℕ} (P : B2Program 521 s) (u : Fin s) (w : B2Wire 521 s)
    (hneq : (P.lines u).left ≠ (P.lines u).right)
    (hand : isAndTypeB2Op (P.lines u).op = true)
    (hread : (P.lines u).left = w ∨ (P.lines u).right = w) :
    Nonempty (AndPortSpec46 P u w) := by
  obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
  by_cases hL : (P.lines u).left = w
  · obtain ⟨neg_p, hneg_p⟩ := andType_nonctrl_left_eq_xor hmin
    have hother : otherWire46 (P.lines u) w = (P.lines u).right := by simp [otherWire46, hL]
    have hnc_ne : (P.lines u).op (!cL) false ≠ (P.lines u).op (!cL) true := by
      rw [hneg_p false, hneg_p true]; cases neg_p <;> decide
    refine ⟨⟨cL, maj, neg_p, (P.lines u).op, hand, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hother, ← hL]; exact hneq.symm
    · rw [hother]; exact P.lines_right_lt u
    · intro w'; rw [hother, hL]; tauto
    · intro z; rw [P.eval_eq_lines z u, hL, hother]
    · intro z hz; rw [P.eval_eq_lines z u, hL, hz]; exact andType_ctrl_left_p6 hmin _
    · intro z hz; rw [P.eval_eq_lines z u, hL, hz, hother]; exact hneg_p _
    · intro Q hQu inMap hcw
      exact b2SimplifyProgramOv_const_of_controlling_left inMap (fun _ => none) Q u cL maj rfl
        (by rw [hQu]; exact andType_ctrl_left_p6 hmin) (by rw [hQu, hL]; exact hcw)
    · intro inMap hncw hcu
      rw [hother]
      obtain ⟨c_u, hcu'⟩ := (isSymConst_eq_true_iff _).mp hcu
      obtain ⟨c₂, hc₂⟩ := b2SimplifyProgram_right_const_of_left_nonctrl_46 inMap P u (!cL) c_u
        (by rw [hL]; exact hncw) hcu' hnc_ne
      exact (isSymConst_eq_true_iff _).mpr ⟨c₂, hc₂⟩
  · have hR : (P.lines u).right = w := hread.resolve_left hL
    obtain ⟨neg_p, hneg_p⟩ := andType_nonctrl_right_eq_xor hmin
    have hother : otherWire46 (P.lines u) w = (P.lines u).left := by simp [otherWire46, hL]
    have hnc_ne : (P.lines u).op false (!cR) ≠ (P.lines u).op true (!cR) := by
      rw [hneg_p false, hneg_p true]; cases neg_p <;> decide
    refine ⟨⟨cR, maj, neg_p, fun a b => (P.lines u).op b a, andType_swap_46 hand,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hother, ← hR]; exact hneq
    · rw [hother]; exact P.lines_left_lt u
    · intro w'; rw [hother, hR]; tauto
    · intro z; rw [P.eval_eq_lines z u, hR, hother]
    · intro z hz; rw [P.eval_eq_lines z u, hR, hz]; exact andType_ctrl_right_p6 hmin _
    · intro z hz; rw [P.eval_eq_lines z u, hR, hz, hother]; exact hneg_p _
    · intro Q hQu inMap hcw
      exact b2SimplifyProgramOv_const_of_controlling_right inMap (fun _ => none) Q u cR maj rfl
        (by rw [hQu]; exact andType_ctrl_right_p6 hmin) (by rw [hQu, hR]; exact hcw)
    · intro inMap hncw hcu
      rw [hother]
      obtain ⟨c_u, hcu'⟩ := (isSymConst_eq_true_iff _).mp hcu
      obtain ⟨c₁, hc₁⟩ := b2SimplifyProgram_left_const_of_right_nonctrl_46 inMap P u (!cR) c_u
        (by rw [hR]; exact hncw) hcu' hnc_ne
      exact (isSymConst_eq_true_iff _).mpr ⟨c₁, hc₁⟩

/-- Universal on-domain constant replacement: replaces gate `u` by `⟨fun _ _ => c_u, .input x₀, .input x₀⟩`
without increasing `linearGateCount` and while preserving `trace` everywhere on `Dom`. -/
private lemma b2_replace_const_on_46 {s : ℕ} (Dom : (Fin 521 → Bool) → Prop)
    (P : B2Program 521 s) (u : Fin s) (x₀ : Fin 521) (c_u : Bool)
    (heq : ∀ z, Dom z → P.eval z u = c_u) :
    ∃ Q : B2Program 521 s,
      (∀ z, Dom z → ∀ w, Q.trace z w = P.trace z w) ∧
      Q.lines u = ⟨fun _ _ => c_u, .input x₀, .input x₀⟩ ∧
      (∀ v : Fin s, v ≠ u → Q.lines v = P.lines v) ∧
      Q.linearGateCount ≤ P.linearGateCount := by
  obtain ⟨Q, hQ_ev, hQ_u, hQ_ne, hQ_lin, _⟩ :=
    b2_exists_replaceGate_on Dom P u (fun _ _ => c_u) (.input x₀) (.input x₀)
      trivial trivial (fun z hz => (heq z hz).symm)
  have hnotlin : isLinearB2Op (fun _ _ => c_u) = false := by cases c_u <;> rfl
  simp only [hnotlin, Bool.false_eq_true, ↓reduceIte, add_zero] at hQ_lin
  refine ⟨Q, fun z hz w => ?_, hQ_u, hQ_ne, by omega⟩
  cases w with
  | input _ => rfl
  | gate v => exact congrFun (hQ_ev z hz) v

/-- Universal on-domain shared-wire 2-AND composition replacement: replaces gate `u` by
`⟨op', w_sh, w_o⟩` with `isLinearB2Op op' = false`, preserving `trace` on `Dom` and never
increasing `linearGateCount`! -/
private lemma b2_replace_shared_and_on_46 {s : ℕ} (Dom : (Fin 521 → Bool) → Prop)
    (P : B2Program 521 s) (u : Fin s) (w_sh w_o : B2Wire 521 s)
    (hlt_sh : b2WireLt w_sh u) (hlt_o : b2WireLt w_o u)
    (op₁ op₂ : B2Op) (hop₁ : isAndTypeB2Op op₁ = true) (hop₂ : isAndTypeB2Op op₂ = true)
    (n₁ n₂ n₃ : Bool)
    (heq : ∀ z, Dom z →
      P.eval z u = op₁ (xor n₁ (P.trace z w_sh))
        (xor n₂ (op₂ (xor n₃ (P.trace z w_sh)) (P.trace z w_o)))) :
    ∃ (Q : B2Program 521 s) (op' : B2Op),
      isLinearB2Op op' = false ∧
      (∀ z, Dom z → ∀ w, Q.trace z w = P.trace z w) ∧
      Q.lines u = ⟨op', w_sh, w_o⟩ ∧
      (∀ v : Fin s, v ≠ u → Q.lines v = P.lines v) ∧
      Q.linearGateCount ≤ P.linearGateCount := by
  let op' : B2Op := fun a b => op₁ (xor n₁ a) (xor n₂ (op₂ (xor n₃ a) b))
  have hnl : isLinearB2Op op' = false := (andType_shared_comp_not_linear hop₁ hop₂ n₁ n₂ n₃).1
  obtain ⟨Q, hQ_ev, hQ_u, hQ_ne, hQ_lin, _⟩ :=
    b2_exists_replaceGate_on Dom P u op' w_sh w_o hlt_sh hlt_o (fun z hz => (heq z hz).symm)
  simp only [hnl, Bool.false_eq_true, ↓reduceIte, add_zero] at hQ_lin
  refine ⟨Q, op', hnl, fun z hz w => ?_, hQ_u, hQ_ne, by omega⟩
  cases w with
  | input _ => rfl
  | gate v => exact congrFun (hQ_ev z hz) v

/-- 1-variable subcube reduction wrapper on `{z | OnSubcube521 U bg z ∧ z x = a}` (`285 ≤ U.card`). -/
private lemma b2_step_one_var_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 285 ≤ U.card) {x : Fin 521} (hxU : x ∈ U) (a b : Bool)
    {s : ℕ} (Q : B2Program 521 s) (outW : B2Wire 521 s) (hlin : Q.linearGateCount = 0)
    (hcomp : ∀ z : Fin 521 → Bool, OnSubcube521 U bg z → z x = a →
      Q.trace z outW = xor b (isValidP521XBool521 z)) :
    let S := b2SimplifyProgram (b2FixOneInMap46 x a) Q
    isSymConst (S.env outW) = false ∧
    ∃ (b' : Bool) (C' : B2Circuit 521 1),
      C'.size + S.eliminated.card = s ∧
      C'.linearGateCount = 0 ∧
      (∀ z : Fin 521 → Bool, OnSubcube521 (U.erase x) (Function.update bg x a) z →
        C'.eval z 0 = xor b' (isValidP521XBool521 z)) := by
  intro S
  have hU_er : 284 ≤ (U.erase x).card := by rw [Finset.card_erase_of_mem hxU]; omega
  have hsound : ∀ z : Fin 521 → Bool, OnSubcube521 (U.erase x) (Function.update bg x a) z →
      (S.env outW).eval S.program z = xor b (isValidP521XBool521 z) := by
    intro z hz
    obtain ⟨hzU, hzx⟩ := onSubcube521_erase_one hxU hz
    have h := b2SimplifyProgramOv_sound (b2FixOneInMap46 x a) (fun _ => none) Q z
      (fun _ _ h => by cases h) outW
    rw [b2FixOneInMap46_eval x a z hzx] at h
    exact h.trans (hcomp z hzU hzx)
  cases hout : S.env outW with
  | const c =>
      exfalso
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase x).card)
      obtain ⟨z, hz, hsep⟩ := p521_subcube_coord_essential (bg := Function.update bg x a) hU_er hi₀
      have hz0 : OnSubcube521 (U.erase x) (Function.update bg x a) (Function.update z i₀ false) :=
        fun k hk => by rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi₀))]; exact hz k hk
      have hz1 : OnSubcube521 (U.erase x) (Function.update bg x a) (Function.update z i₀ true) :=
        fun k hk => by rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi₀))]; exact hz k hk
      have h0 := hsound _ hz0; rw [hout, B2SymWire.eval] at h0
      have h1 := hsound _ hz1; rw [hout, B2SymWire.eval] at h1
      exact hsep (bool_xor_inj (h0.symm.trans h1))
  | wire neg w' =>
      refine ⟨rfl, xor b neg, ⟨S.size, S.program, fun _ => w'⟩, ?_, ?_, ?_⟩
      · exact b2SimplifyProgramOv_size_add_eliminated (b2FixOneInMap46 x a) (fun _ => none) Q
      · have hl := b2SimplifyProgramOv_linear_add_eliminated (b2FixOneInMap46 x a) (fun _ => none) Q
        change S.program.linearGateCount + _ = Q.linearGateCount at hl
        unfold B2Circuit.linearGateCount; dsimp only; omega
      · intro z hz
        have h := hsound z hz; rw [hout, B2SymWire.eval] at h
        change S.program.trace z w' = _
        have h2 := (bool_xor_eq_iff neg (S.program.trace z w') _).mp h
        rw [h2]; cases b <;> cases neg <;> cases isValidP521XBool521 z <;> rfl

/-- 2-variable subcube reduction wrapper on `{z | OnSubcube521 U bg z ∧ z x = a ∧ z y = ay}` (`286 ≤ U.card`). -/
private lemma b2_step_two_var_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 286 ≤ U.card) {x y : Fin 521} (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
    (a ay b : Bool) (C : B2Circuit 521 1) (hlin : C.linearGateCount = 0)
    (hcomp : ∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
      C.eval z 0 = xor b (isValidP521XBool521 z)) :
    let S := b2SimplifyProgram (b2FixTwoInMap x a y ay) C.program
    isSymConst (S.env (C.outputs 0)) = false ∧
    ∃ (b' : Bool) (C' : B2Circuit 521 1),
      C'.size + S.eliminated.card = C.size ∧
      C'.linearGateCount = 0 ∧
      (∀ z : Fin 521 → Bool,
        OnSubcube521 ((U.erase x).erase y) (Function.update (Function.update bg x a) y ay) z →
        C'.eval z 0 = xor b' (isValidP521XBool521 z)) := by
  intro S
  have hy_er : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
  have hU_er2 : 284 ≤ ((U.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxU]; omega
  have hsound : ∀ z : Fin 521 → Bool,
      OnSubcube521 ((U.erase x).erase y) (Function.update (Function.update bg x a) y ay) z →
      (S.env (C.outputs 0)).eval S.program z = xor b (isValidP521XBool521 z) := by
    intro z hz
    obtain ⟨hzU, hzx, hzy⟩ := onSubcube521_erase_two hxU hyU hxy hz
    have h := b2SimplifyProgramOv_sound (b2FixTwoInMap x a y ay) (fun _ => none) C.program z
      (fun _ _ h => by cases h) (C.outputs 0)
    rw [b2FixTwoInMap_eval hxy a ay z hzx hzy] at h
    exact h.trans (hcomp z hzU)
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < ((U.erase x).erase y).card)
      obtain ⟨z, hz, hsep⟩ := p521_subcube_coord_essential
        (bg := Function.update (Function.update bg x a) y ay) hU_er2 hi₀
      have hz0 : OnSubcube521 ((U.erase x).erase y)
          (Function.update (Function.update bg x a) y ay) (Function.update z i₀ false) :=
        fun k hk => by rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi₀))]; exact hz k hk
      have hz1 : OnSubcube521 ((U.erase x).erase y)
          (Function.update (Function.update bg x a) y ay) (Function.update z i₀ true) :=
        fun k hk => by rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hi₀))]; exact hz k hk
      have h0 := hsound _ hz0; rw [hout, B2SymWire.eval] at h0
      have h1 := hsound _ hz1; rw [hout, B2SymWire.eval] at h1
      exact hsep (bool_xor_inj (h0.symm.trans h1))
  | wire neg w' =>
      refine ⟨rfl, xor b neg, ⟨S.size, S.program, fun _ => w'⟩, ?_, ?_, ?_⟩
      · exact b2SimplifyProgramOv_size_add_eliminated (b2FixTwoInMap x a y ay) (fun _ => none) C.program
      · have hl := b2SimplifyProgramOv_linear_add_eliminated (b2FixTwoInMap x a y ay) (fun _ => none) C.program
        change S.program.linearGateCount + _ = C.program.linearGateCount at hl
        unfold B2Circuit.linearGateCount at hlin ⊢; dsimp only; omega
      · intro z hz
        have h := hsound z hz; rw [hout, B2SymWire.eval] at h
        change S.program.trace z w' = _
        have h2 := (bool_xor_eq_iff neg (S.program.trace z w') _).mp h
        rw [h2]; cases b <;> cases neg <;> cases isValidP521XBool521 z <;> rfl

/-- On any subcube of dimension `285 ≤ U.card`, BOTH inputs `x, y ∈ U` of an `AND`-type input gate `g₀`
MUST have another reader `g₁ ≠ g₀` and `g₂ ≠ g₀`! -/
private lemma b2_input_gate_both_fanout_ge_two_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 285 ≤ U.card) (b : Bool) (C : B2Circuit 521 1)
    (hcomp : ∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
      C.eval z 0 = xor b (isValidP521XBool521 z))
    (g₀ : Fin C.size) {x y : Fin 521} (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
    (hg₀_l : (C.program.lines g₀).left = .input x)
    (hg₀_r : (C.program.lines g₀).right = .input y)
    (hg₀_and : isAndTypeB2Op (C.program.lines g₀).op = true) :
    (∃ g₁ : Fin C.size, g₁ ≠ g₀ ∧
      ((C.program.lines g₁).left = .input x ∨ (C.program.lines g₁).right = .input x)) ∧
    (∃ g₂ : Fin C.size, g₂ ≠ g₀ ∧
      ((C.program.lines g₂).left = .input y ∨ (C.program.lines g₂).right = .input y)) := by
  obtain ⟨cL₀, cR₀, maj₀, hmin₀⟩ := andType_unique_minority_p6 hg₀_and
  have hout_not_in := (p521_subcube_base_size_and_output (by omega) b C hcomp).2.2
  constructor
  · by_contra hno
    push Not at hno
    have hx_er : x ∈ U.erase y := Finset.mem_erase.mpr ⟨hxy, hxU⟩
    have hU_er : 284 ≤ (U.erase y).card := by rw [Finset.card_erase_of_mem hyU]; omega
    obtain ⟨z, hz, hsep⟩ := p521_subcube_coord_essential (bg := Function.update bg y cR₀) hU_er hx_er
    let z₀ := Function.update z x false
    let z₁ := Function.update z x true
    have hz₀_er : OnSubcube521 (U.erase y) (Function.update bg y cR₀) z₀ := fun k hk => by
      dsimp only [z₀]
      rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hx_er))]; exact hz k hk
    have hz₁_er : OnSubcube521 (U.erase y) (Function.update bg y cR₀) z₁ := fun k hk => by
      dsimp only [z₁]
      rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hx_er))]; exact hz k hk
    obtain ⟨hz₀U, hz₀y⟩ := onSubcube521_erase_one hyU hz₀_er
    obtain ⟨hz₁U, hz₁y⟩ := onSubcube521_erase_one hyU hz₁_er
    have hev : ∀ idx : ℕ, ∀ hidx : idx < C.size,
        C.program.eval z₀ ⟨idx, hidx⟩ = C.program.eval z₁ ⟨idx, hidx⟩ := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
          intro hidx
          let u : Fin C.size := ⟨idx, hidx⟩
          by_cases hug : u = g₀
          · change C.program.eval z₀ u = C.program.eval z₁ u
            rw [hug, C.program.eval_eq_lines z₀ g₀, C.program.eval_eq_lines z₁ g₀,
              hg₀_l, hg₀_r, B2Program.trace_input, B2Program.trace_input,
              B2Program.trace_input, B2Program.trace_input, hz₀y, hz₁y,
              andType_ctrl_right_p6 hmin₀, andType_ctrl_right_p6 hmin₀]
          · rw [C.program.eval_eq_lines z₀ u, C.program.eval_eq_lines z₁ u]
            have hL : C.program.trace z₀ (C.program.lines u).left =
                C.program.trace z₁ (C.program.lines u).left := by
              have hlt := C.program.lines_left_lt u
              cases hl : (C.program.lines u).left with
              | gate v => rw [hl] at hlt; exact ih v.val hlt v.isLt
              | input k =>
                  have hkx : k ≠ x := fun h => (hno u hug).1 (hl.trans (congrArg B2Wire.input h))
                  simp only [z₀, z₁, B2Program.trace_input, Function.update_of_ne hkx]
            have hR : C.program.trace z₀ (C.program.lines u).right =
                C.program.trace z₁ (C.program.lines u).right := by
              have hlt := C.program.lines_right_lt u
              cases hr : (C.program.lines u).right with
              | gate v => rw [hr] at hlt; exact ih v.val hlt v.isLt
              | input k =>
                  have hkx : k ≠ x := fun h => (hno u hug).2 (hr.trans (congrArg B2Wire.input h))
                  simp only [z₀, z₁, B2Program.trace_input, Function.update_of_ne hkx]
            rw [hL, hR]
    cases hout : C.outputs 0 with
    | input k => exact hout_not_in k hout
    | gate outG =>
        have hc0 := hcomp z₀ hz₀U
        have hc1 := hcomp z₁ hz₁U
        change C.program.trace z₀ (C.outputs 0) = _ at hc0
        change C.program.trace z₁ (C.outputs 0) = _ at hc1
        rw [hout, B2Program.trace_gate] at hc0 hc1
        have heq := (hc0.symm.trans (hev outG.val outG.isLt)).trans hc1
        exact hsep (bool_xor_inj heq)
  · by_contra hno
    push Not at hno
    have hy_er : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
    have hU_er : 284 ≤ (U.erase x).card := by rw [Finset.card_erase_of_mem hxU]; omega
    obtain ⟨z, hz, hsep⟩ := p521_subcube_coord_essential (bg := Function.update bg x cL₀) hU_er hy_er
    let z₀ := Function.update z y false
    let z₁ := Function.update z y true
    have hz₀_er : OnSubcube521 (U.erase x) (Function.update bg x cL₀) z₀ := fun k hk => by
      dsimp only [z₀]
      rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hy_er))]; exact hz k hk
    have hz₁_er : OnSubcube521 (U.erase x) (Function.update bg x cL₀) z₁ := fun k hk => by
      dsimp only [z₁]
      rw [Function.update_of_ne (fun h => hk (by rw [h]; exact hy_er))]; exact hz k hk
    obtain ⟨hz₀U, hz₀x⟩ := onSubcube521_erase_one hxU hz₀_er
    obtain ⟨hz₁U, hz₁x⟩ := onSubcube521_erase_one hxU hz₁_er
    have hev : ∀ idx : ℕ, ∀ hidx : idx < C.size,
        C.program.eval z₀ ⟨idx, hidx⟩ = C.program.eval z₁ ⟨idx, hidx⟩ := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
          intro hidx
          let u : Fin C.size := ⟨idx, hidx⟩
          by_cases hug : u = g₀
          · change C.program.eval z₀ u = C.program.eval z₁ u
            rw [hug, C.program.eval_eq_lines z₀ g₀, C.program.eval_eq_lines z₁ g₀,
              hg₀_l, hg₀_r, B2Program.trace_input, B2Program.trace_input,
              B2Program.trace_input, B2Program.trace_input, hz₀x, hz₁x,
              andType_ctrl_left_p6 hmin₀, andType_ctrl_left_p6 hmin₀]
          · rw [C.program.eval_eq_lines z₀ u, C.program.eval_eq_lines z₁ u]
            have hL : C.program.trace z₀ (C.program.lines u).left =
                C.program.trace z₁ (C.program.lines u).left := by
              have hlt := C.program.lines_left_lt u
              cases hl : (C.program.lines u).left with
              | gate v => rw [hl] at hlt; exact ih v.val hlt v.isLt
              | input k =>
                  have hky : k ≠ y := fun h => (hno u hug).1 (hl.trans (congrArg B2Wire.input h))
                  simp only [z₀, z₁, B2Program.trace_input, Function.update_of_ne hky]
            have hR : C.program.trace z₀ (C.program.lines u).right =
                C.program.trace z₁ (C.program.lines u).right := by
              have hlt := C.program.lines_right_lt u
              cases hr : (C.program.lines u).right with
              | gate v => rw [hr] at hlt; exact ih v.val hlt v.isLt
              | input k =>
                  have hky : k ≠ y := fun h => (hno u hug).2 (hr.trans (congrArg B2Wire.input h))
                  simp only [z₀, z₁, B2Program.trace_input, Function.update_of_ne hky]
            rw [hL, hR]
    cases hout : C.outputs 0 with
    | input k => exact hout_not_in k hout
    | gate outG =>
        have hc0 := hcomp z₀ hz₀U
        have hc1 := hcomp z₁ hz₁U
        change C.program.trace z₀ (C.outputs 0) = _ at hc0
        change C.program.trace z₁ (C.outputs 0) = _ at hc1
        rw [hout, B2Program.trace_gate] at hc0 hc1
        have heq := (hc0.symm.trans (hev outG.val outG.isLt)).trans hc1
        exact hsep (bool_xor_inj heq)

/-- Whenever two non-adjacent gates `a < b` BOTH simplify to constants in `S` (under no dead gates
and non-constant output), `4 ≤ S.eliminated.card`! -/
private lemma b2_four_elim_of_two_nonadj_const_46 {s : ℕ}
    (P : B2Program 521 s) (outW : B2Wire 521 s)
    (hno_dead : ∀ u : Fin s, outW = .gate u ∨
      ∃ v : Fin s, (P.lines v).left = .gate u ∨ (P.lines v).right = .gate u)
    (inMap : Fin 521 → B2SymWire 521 0)
    (hout_nc : isSymConst ((b2SimplifyProgram inMap P).env outW) = false)
    (a b : Fin s) (hab_lt : a.val < b.val)
    (hb_not_read_a : (P.lines b).left ≠ .gate a ∧ (P.lines b).right ≠ .gate a)
    (ca cb : Bool)
    (ha_c : (b2SimplifyProgram inMap P).env (.gate a) = .const ca)
    (hb_c : (b2SimplifyProgram inMap P).env (.gate b) = .const cb) :
    4 ≤ (b2SimplifyProgram inMap P).eliminated.card := by
  let S := b2SimplifyProgram inMap P
  have hab : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab_lt
  have ha_el : a ∈ S.eliminated := b2SimplifyProgram_const_mem_eliminated inMap P a ca ha_c
  have hb_el : b ∈ S.eliminated := b2SimplifyProgram_const_mem_eliminated inMap P b cb hb_c
  have ha_not_out : outW ≠ .gate a := fun ho => by rw [ho, ha_c] at hout_nc; cases hout_nc
  have hb_not_out : outW ≠ .gate b := fun ho => by rw [ho, hb_c] at hout_nc; cases hout_nc
  obtain ⟨ra, hra⟩ := (hno_dead a).resolve_left ha_not_out
  obtain ⟨rb, hrb⟩ := (hno_dead b).resolve_left hb_not_out
  have ha_lt_ra : a.val < ra.val := by
    rcases hra with hl | hr
    · have h := P.lines_left_lt ra; rw [hl] at h; exact h
    · have h := P.lines_right_lt ra; rw [hr] at h; exact h
  have hb_lt_rb : b.val < rb.val := by
    rcases hrb with hl | hr
    · have h := P.lines_left_lt rb; rw [hl] at h; exact h
    · have h := P.lines_right_lt rb; rw [hr] at h; exact h
  have hra_ne_b : ra ≠ b := fun h => by
    subst h; rcases hra with hl | hr <;> [exact hb_not_read_a.1 hl; exact hb_not_read_a.2 hr]
  have hra_el : ra ∈ S.eliminated :=
    b2SimplifyProgramOv_elim_of_const_arg inMap (fun _ => none) P ra ca
      (by rcases hra with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact ha_c)
  have hrb_el : rb ∈ S.eliminated :=
    b2SimplifyProgramOv_elim_of_const_arg inMap (fun _ => none) P rb cb
      (by rcases hrb with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hb_c)
  by_cases hrab : ra = rb
  · subst hrab
    have hboth : (S.env (P.lines ra).left = .const ca ∧ S.env (P.lines ra).right = .const cb) ∨
        (S.env (P.lines ra).left = .const cb ∧ S.env (P.lines ra).right = .const ca) := by
      rcases hra with hal | har
      · rcases hrb with hbl | hbr
        · exfalso; rw [hal] at hbl; cases hbl; exact hab rfl
        · left; rw [hal, hbr]; exact ⟨ha_c, hb_c⟩
      · rcases hrb with hbl | hbr
        · right; rw [hbl, har]; exact ⟨hb_c, ha_c⟩
        · exfalso; rw [har] at hbr; cases hbr; exact hab rfl
    have hra_c_ex : ∃ cra : Bool, S.env (.gate ra) = .const cra := by
      rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨c, _, hc⟩ := b2SimplifyProgramOv_const_of_both_const inMap (fun _ => none) P ra ca cb h1 h2
        exact ⟨c, hc⟩
      · obtain ⟨c, _, hc⟩ := b2SimplifyProgramOv_const_of_both_const inMap (fun _ => none) P ra cb ca h1 h2
        exact ⟨c, hc⟩
    obtain ⟨cra, hra_c⟩ := hra_c_ex
    have hra_not_out : outW ≠ .gate ra := fun ho => by rw [ho, hra_c] at hout_nc; cases hout_nc
    obtain ⟨rm, hrm⟩ := (hno_dead ra).resolve_left hra_not_out
    have hra_lt_rm : ra.val < rm.val := by
      rcases hrm with hl | hr
      · have h := P.lines_left_lt rm; rw [hl] at h; exact h
      · have h := P.lines_right_lt rm; rw [hr] at h; exact h
    have hrm_el : rm ∈ S.eliminated :=
      b2SimplifyProgramOv_elim_of_const_arg inMap (fun _ => none) P rm cra
        (by rcases hrm with hl | hr <;> [left; right] <;> [rw [hl]; rw [hr]] <;> exact hra_c)
    exact four_le_card_of_mem_46 ha_el hb_el hra_el hrm_el
      hab (by omega) (by omega) hra_ne_b.symm (by omega) (by omega)
  · exact four_le_card_of_mem_46 ha_el hb_el hra_el hrb_el
      hab (by omega) (by omega) hra_ne_b.symm (by omega) hrab

/-- Same-pair contradiction (`B2`): if `g₀` and `g₁` are the ONLY readers of `x` and `y` (`285 ≤ U.card`),
then `(op₀, op₁)` CANNOT agree on `(false, false) = (true, true)` or `(false, true) = (true, false)`! -/
private lemma b2_same_pair_no_diag_inv_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 285 ≤ U.card) (b : Bool) (C : B2Circuit 521 1)
    (hcomp : ∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
      C.eval z 0 = xor b (isValidP521XBool521 z))
    (g₀ g₁ : Fin C.size) {x y : Fin 521} (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
    (hg₀_l : (C.program.lines g₀).left = .input x)
    (hg₀_r : (C.program.lines g₀).right = .input y)
    (op₁ : B2Op)
    (hg₁_ev : ∀ z : Fin 521 → Bool, C.program.eval z g₁ = op₁ (z x) (z y))
    (honly_x : ∀ u : Fin C.size, u ≠ g₀ → u ≠ g₁ →
      (C.program.lines u).left ≠ .input x ∧ (C.program.lines u).right ≠ .input x)
    (honly_y : ∀ u : Fin C.size, u ≠ g₀ → u ≠ g₁ →
      (C.program.lines u).left ≠ .input y ∧ (C.program.lines u).right ≠ .input y)
    (p q : Bool × Bool) (hpq : p ≠ q)
    (hinv₀ : (C.program.lines g₀).op p.1 p.2 = (C.program.lines g₀).op q.1 q.2)
    (hinv₁ : op₁ p.1 p.2 = op₁ q.1 q.2) : False := by
  have hout_not_in := (p521_subcube_base_size_and_output (by omega) b C hcomp).2.2
  obtain ⟨z, hz, hsep⟩ := p521_subcube_strongSep (bg := bg) hU hxU hyU hxy p q hpq
  let zp := Function.update (Function.update z x p.1) y p.2
  let zq := Function.update (Function.update z x q.1) y q.2
  have hzpU : OnSubcube521 U bg zp := fun k hk => by
    have hky : k ≠ y := fun h => hk (by rw [h]; exact hyU)
    have hkx : k ≠ x := fun h => hk (by rw [h]; exact hxU)
    simp only [zp, Function.update_of_ne hky, Function.update_of_ne hkx, hz k hk]
  have hzqU : OnSubcube521 U bg zq := fun k hk => by
    have hky : k ≠ y := fun h => hk (by rw [h]; exact hyU)
    have hkx : k ≠ x := fun h => hk (by rw [h]; exact hxU)
    simp only [zq, Function.update_of_ne hky, Function.update_of_ne hkx, hz k hk]
  have hzpx : zp x = p.1 := by simp only [zp, Function.update_of_ne hxy, Function.update_self]
  have hzpy : zp y = p.2 := by simp only [zp, Function.update_self]
  have hzqx : zq x = q.1 := by simp only [zq, Function.update_of_ne hxy, Function.update_self]
  have hzqy : zq y = q.2 := by simp only [zq, Function.update_self]
  have hev : ∀ idx : ℕ, ∀ hidx : idx < C.size,
      C.program.eval zp ⟨idx, hidx⟩ = C.program.eval zq ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        let u : Fin C.size := ⟨idx, hidx⟩
        by_cases hug₀ : u = g₀
        · change C.program.eval zp u = C.program.eval zq u
          rw [hug₀, C.program.eval_eq_lines zp g₀, C.program.eval_eq_lines zq g₀,
            hg₀_l, hg₀_r, B2Program.trace_input, B2Program.trace_input,
            B2Program.trace_input, B2Program.trace_input, hzpx, hzpy, hzqx, hzqy, hinv₀]
        · by_cases hug₁ : u = g₁
          · change C.program.eval zp u = C.program.eval zq u
            rw [hug₁, hg₁_ev zp, hg₁_ev zq, hzpx, hzpy, hzqx, hzqy, hinv₁]
          · rw [C.program.eval_eq_lines zp u, C.program.eval_eq_lines zq u]
            have hL : C.program.trace zp (C.program.lines u).left =
                C.program.trace zq (C.program.lines u).left := by
              have hlt := C.program.lines_left_lt u
              cases hl : (C.program.lines u).left with
              | gate v => rw [hl] at hlt; exact ih v.val hlt v.isLt
              | input k =>
                  have hkx : k ≠ x := fun h => (honly_x u hug₀ hug₁).1 (hl.trans (congrArg B2Wire.input h))
                  have hky : k ≠ y := fun h => (honly_y u hug₀ hug₁).1 (hl.trans (congrArg B2Wire.input h))
                  simp only [zp, zq, B2Program.trace_input, Function.update_of_ne hky, Function.update_of_ne hkx]
            have hR : C.program.trace zp (C.program.lines u).right =
                C.program.trace zq (C.program.lines u).right := by
              have hlt := C.program.lines_right_lt u
              cases hr : (C.program.lines u).right with
              | gate v => rw [hr] at hlt; exact ih v.val hlt v.isLt
              | input k =>
                  have hkx : k ≠ x := fun h => (honly_x u hug₀ hug₁).2 (hr.trans (congrArg B2Wire.input h))
                  have hky : k ≠ y := fun h => (honly_y u hug₀ hug₁).2 (hr.trans (congrArg B2Wire.input h))
                  simp only [zp, zq, B2Program.trace_input, Function.update_of_ne hky, Function.update_of_ne hkx]
            rw [hL, hR]
  cases hout : C.outputs 0 with
  | input k => exact hout_not_in k hout
  | gate outG =>
      have hcp := hcomp zp hzpU
      have hcq := hcomp zq hzqU
      change C.program.trace zp (C.outputs 0) = _ at hcp
      change C.program.trace zq (C.outputs 0) = _ at hcq
      rw [hout, B2Program.trace_gate] at hcp hcq
      have heq := (hcp.symm.trans (hev outG.val outG.isLt)).trans hcq
      exact hsep (bool_xor_inj heq)

set_option maxHeartbeats 800000 in
/-- Pure `Finset` combinatorics of the Case-`B3D` 2-variable fallback: when all 1-variable `≥ 4`
branches (`B1`–`B3C`, `fanout(g₁) ≥ 2`, `fanout(g₂) ≥ 2`, `1a`, `1b`, `1c`, `cascade`, `G6`, `G6'`, `G6''`)
are false and `(N3)` (triangle-free DAG!) holds, `b2_two_var_double_count` forces
`7 ≤ (b2SimplifyProgram (b2FixTwoInMap x (!cL₀) y (!cR₀)) P).eliminated.card`! -/
private lemma b2_case3D_two_var_ge_seven_46 {s : ℕ} (P : B2Program 521 s) (outW : B2Wire 521 s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧
      isAndTypeB2Op (P.lines u).op = true)
    (hno_dead : ∀ u : Fin s, outW = .gate u ∨
      ∃ v : Fin s, (P.lines v).left = .gate u ∨ (P.lines v).right = .gate u)
    (hN3 : ∀ (v u : Fin s) (w : B2Wire 521 s),
      ((P.lines v).left = w ∨ (P.lines v).right = w) →
      ((P.lines u).left = .gate v ∨ (P.lines u).right = .gate v) →
      (P.lines u).left ≠ w ∧ (P.lines u).right ≠ w)
    (g₀ g₁ g₂ h u₁ u₂ : Fin s) (x y : Fin 521) (hxy : x ≠ y)
    (hg₀_zero : g₀.val = 0)
    (hg₀_l : (P.lines g₀).left = .input x) (hg₀_r : (P.lines g₀).right = .input y)
    (hg₁_ne_g₀ : g₁ ≠ g₀) (hg₂_ne_g₀ : g₂ ≠ g₀) (hh_ne_g₀ : h ≠ g₀)
    (hg₁_ne_g₂ : g₁ ≠ g₂) (hh_ne_g₁ : h ≠ g₁) (hh_ne_g₂ : h ≠ g₂)
    (honly_x : ∀ u : Fin s, u ≠ g₀ →
      (((P.lines u).left = .input x ∨ (P.lines u).right = .input x) ↔ u = g₁))
    (honly_y : ∀ u : Fin s, u ≠ g₀ →
      (((P.lines u).left = .input y ∨ (P.lines u).right = .input y) ↔ u = g₂))
    (honly_g₀ : ∀ u : Fin s, u ≠ g₀ →
      (((P.lines u).left = .gate g₀ ∨ (P.lines u).right = .gate g₀) ↔ u = h))
    (honly_g₁ : ∀ u : Fin s,
      ((P.lines u).left = .gate g₁ ∨ (P.lines u).right = .gate g₁) ↔ u = u₁)
    (honly_g₂ : ∀ u : Fin s,
      ((P.lines u).left = .gate g₂ ∨ (P.lines u).right = .gate g₂) ↔ u = u₂)
    (hnot_1a_1 : u₁ ≠ g₂) (hnot_1a_2 : u₂ ≠ g₁)
    (hnot_1b_1 : ∃ r : Fin s, ((P.lines r).left = .gate h ∨ (P.lines r).right = .gate h) ∧ r ≠ g₁)
    (hnot_1b_2 : ∃ r : Fin s, ((P.lines r).left = .gate h ∨ (P.lines r).right = .gate h) ∧ r ≠ g₂)
    (hnot_1b_3 : ¬ (((P.lines g₁).left = .gate h ∨ (P.lines g₁).right = .gate h) ∧
                    ((P.lines g₂).left = .gate h ∨ (P.lines g₂).right = .gate h) ∧
                    ∀ r : Fin s, ((P.lines r).left = .gate h ∨ (P.lines r).right = .gate h) →
                      (r = g₁ ∨ r = g₂)))
    (hnot_1c_1 : u₁ ≠ h) (hnot_1c_2 : u₂ ≠ h)
    (a ay cg₀ c₁ c₂ ch : Bool)
    (hout_nc : isSymConst ((b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env outW) = false)
    (hg₀_c : (b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (.gate g₀) = .const cg₀)
    (hg₁_c : (b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (.gate g₁) = .const c₁)
    (hg₂_c : (b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (.gate g₂) = .const c₂)
    (hh_c : (b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (.gate h) = .const ch)
    (hnot_casc_1 : isSymConst ((b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (.gate u₁)) = true →
      isSymConst ((b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (otherWire46 (P.lines u₁) (.gate g₁))) = true)
    (hnot_casc_2 : isSymConst ((b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (.gate u₂)) = true →
      isSymConst ((b2SimplifyProgram (b2FixTwoInMap x a y ay) P).env (otherWire46 (P.lines u₂) (.gate g₂))) = true)
    (hnot_G6 : ¬ (u₁ = u₂ ∧ ∀ r : Fin s,
      ((P.lines r).left = .gate u₁ ∨ (P.lines r).right = .gate u₁) → r = h))
    (hnot_G6p1 : ¬ ((∀ r : Fin s, ((P.lines r).left = .gate h ∨ (P.lines r).right = .gate h) → r = u₁) ∧
      (∀ r : Fin s, ((P.lines r).left = .gate u₁ ∨ (P.lines r).right = .gate u₁) → r = g₂)))
    (hnot_G6p2 : ¬ ((∀ r : Fin s, ((P.lines r).left = .gate h ∨ (P.lines r).right = .gate h) → r = u₂) ∧
      (∀ r : Fin s, ((P.lines r).left = .gate u₂ ∨ (P.lines r).right = .gate u₂) → r = g₁))) :
    7 ≤ (b2SimplifyProgram (b2FixTwoInMap x a y ay) P).eliminated.card := by
  let S := b2SimplifyProgram (b2FixTwoInMap x a y ay) P
  change 7 ≤ S.eliminated.card
  let E : Finset (Fin s) := S.eliminated.erase g₀
  let E_const : Finset (Fin s) := E.filter fun u => isSymConst (S.env (.gate u)) = true
  let W_const : Finset (B2Wire 521 s) :=
    ({.input x, .input y, .gate g₀} : Finset (B2Wire 521 s)) ∪ E_const.image B2Wire.gate
  let readersRest : B2Wire 521 s → Finset (Fin s) := fun w =>
    (Finset.univ.erase g₀).filter fun u => (P.lines u).left = w ∨ (P.lines u).right = w
  let W_dead : Finset (B2Wire 521 s) :=
    W_const.filter fun w => (readersRest w ∩ E_const) = ∅
  let constIns : Fin s → Finset (B2Wire 521 s) := fun u =>
    ({(P.lines u).left, (P.lines u).right} : Finset (B2Wire 521 s)).filter fun w => w ∈ W_const
  let B : Finset (Fin s) := E_const.filter fun u => (constIns u).card ≤ 1
  let F : ℕ := ∑ w ∈ W_const, ((readersRest w).card - 1)
  have hg₁_read : (P.lines g₁).left = .input x ∨ (P.lines g₁).right = .input x :=
    (honly_x g₁ hg₁_ne_g₀).mpr rfl
  have hg₂_read : (P.lines g₂).left = .input y ∨ (P.lines g₂).right = .input y :=
    (honly_y g₂ hg₂_ne_g₀).mpr rfl
  have hh_read : (P.lines h).left = .gate g₀ ∨ (P.lines h).right = .gate g₀ :=
    (honly_g₀ h hh_ne_g₀).mpr rfl
  obtain ⟨hineq1, hineq2⟩ := b2_two_var_double_count P outW hno_dead g₀ x y hxy hg₀_l hg₀_r
    a ay cg₀ hg₀_c hout_nc ⟨g₁, hg₁_ne_g₀, hg₁_read⟩ ⟨g₂, hg₂_ne_g₀, hg₂_read⟩ ⟨h, hh_ne_g₀, hh_read⟩
  change (1 + E_const.card + W_dead.card ≤ S.eliminated.card) at hineq1
  change (4 + B.card + F ≤ S.eliminated.card) at hineq2
  have hmem_Ec : ∀ u : Fin s, u ≠ g₀ → ∀ cu : Bool, S.env (.gate u) = .const cu → u ∈ E_const :=
    fun u hne cu hcu => Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hne, b2SimplifyProgram_const_mem_eliminated _ P u cu hcu⟩,
       by rw [hcu]; rfl⟩
  have hg₁_Ec : g₁ ∈ E_const := hmem_Ec g₁ hg₁_ne_g₀ c₁ hg₁_c
  have hg₂_Ec : g₂ ∈ E_const := hmem_Ec g₂ hg₂_ne_g₀ c₂ hg₂_c
  have hh_Ec : h ∈ E_const := hmem_Ec h hh_ne_g₀ ch hh_c
  have hEc_ge3 : 3 ≤ E_const.card :=
    three_le_card_of_mem_46 hg₁_Ec hg₂_Ec hh_Ec hg₁_ne_g₂ hh_ne_g₁.symm hh_ne_g₂.symm
  -- Helper: no gate ever reads `g₀`-impossible wires, and `g₀` never reads `.gate v` (`g₀.val = 0`)!
  have hg₀_not_read_gate : ∀ v : Fin s, ¬ ((P.lines g₀).left = .gate v ∨ (P.lines g₀).right = .gate v) := by
    intro v hrv; rw [hg₀_l, hg₀_r] at hrv; rcases hrv with h | h <;> cases h
  have hread_lt : ∀ (v u : Fin s), ((P.lines u).left = .gate v ∨ (P.lines u).right = .gate v) → v.val < u.val := by
    intro v u hru
    rcases hru with hl | hr
    · have hlt := P.lines_left_lt u; rw [hl] at hlt; exact hlt
    · have hlt := P.lines_right_lt u; rw [hr] at hlt; exact hlt
  -- Topologically maximal gate `v_max ∈ E_const` ALWAYS has `.gate v_max ∈ W_dead`!
  obtain ⟨v_max, hv_max_Ec, hv_max_ge⟩ := Finset.exists_max_image E_const Fin.val ⟨g₁, hg₁_Ec⟩
  have hv_max_dead : (B2Wire.gate (n := 521) v_max) ∈ W_dead := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hv_max_Ec)), ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases Finset.mem_inter.mp hu with ⟨hu_rr, hu_Ec⟩
    have hlt := hread_lt v_max u (Finset.mem_filter.mp hu_rr).2
    have hle := hv_max_ge u hu_Ec
    omega
  have hWdead_ge1 : 1 ≤ W_dead.card := Finset.card_pos.mpr ⟨.gate v_max, hv_max_dead⟩
  -- **Case 1: `5 ≤ E_const.card` → `1 + 5 + 1 = 7 ≤ S.eliminated.card` immediately!**
  by_cases hEc5 : 5 ≤ E_const.card
  · omega
  -- Helper characterization of `W_const`, `B`, `F`, `readersRest (.gate g₁)`, `readersRest (.gate g₂)`:
  have hW_iff : ∀ w : B2Wire 521 s, w ∈ W_const ↔ isSymConst (S.env w) = true := by
    intro w
    cases w with
    | input k =>
        rw [b2SimplifyProgram_fixTwo_input_const_iff hxy a ay P k]
        simp only [W_const, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          B2Wire.input.injEq, reduceCtorEq, Finset.mem_image, and_false, exists_false, or_false]
    | gate u =>
        simp only [W_const, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          B2Wire.gate.injEq, reduceCtorEq, false_or, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · rw [hg₀_c]; rfl
          · exact (Finset.mem_filter.mp hv).2
        · intro hc
          by_cases hug : u = g₀
          · exact Or.inl hug
          · obtain ⟨cu, hcu⟩ := (isSymConst_eq_true_iff _).mp hc
            exact Or.inr ⟨u, hmem_Ec u hug cu hcu, rfl⟩
  have hu₁_read : (P.lines u₁).left = .gate g₁ ∨ (P.lines u₁).right = .gate g₁ :=
    (honly_g₁ u₁).mpr rfl
  have hu₂_read : (P.lines u₂).left = .gate g₂ ∨ (P.lines u₂).right = .gate g₂ :=
    (honly_g₂ u₂).mpr rfl
  have hu₁_ne_g₀ : u₁ ≠ g₀ := fun h => hg₀_not_read_gate g₁ (by rw [← h]; exact hu₁_read)
  have hu₂_ne_g₀ : u₂ ≠ g₀ := fun h => hg₀_not_read_gate g₂ (by rw [← h]; exact hu₂_read)
  have hu₁_ne_g₁ : u₁ ≠ g₁ := fun h => lt_irrefl _ (by have := hread_lt g₁ u₁ hu₁_read; rw [h] at this; exact this)
  have hu₂_ne_g₂ : u₂ ≠ g₂ := fun h => lt_irrefl _ (by have := hread_lt g₂ u₂ hu₂_read; rw [h] at this; exact this)
  have hrr_g₁ : readersRest (.gate g₁) = {u₁} := by
    ext u; simp only [readersRest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_singleton, honly_g₁]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hu₁_ne_g₀, h⟩⟩
  have hrr_g₂ : readersRest (.gate g₂) = {u₂} := by
    ext u; simp only [readersRest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_singleton, honly_g₂]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hu₂_ne_g₀, h⟩⟩
  -- Helper: `u ∈ B` whenever `otherWire46 (P.lines u) w₀ ∉ W_const` (for `w₀` read by `u`)!
  have hmem_B_of_other_not_W : ∀ (u : Fin s) (w₀ : B2Wire 521 s),
      u ∈ E_const → ((P.lines u).left = w₀ ∨ (P.lines u).right = w₀) →
      otherWire46 (P.lines u) w₀ ∉ W_const → u ∈ B := by
    intro u w₀ huEc hr hnotW
    refine Finset.mem_filter.mpr ⟨huEc, ?_⟩
    have hsub : constIns u ⊆ {w₀} := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hlr, hwW⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlr ⊢
      obtain ⟨spec⟩ := b2_andGate_port_spec_46 P u w₀ (hnorm u).1 (hnorm u).2 hr
      rcases (spec.ports_iff w).mp (hlr.imp Eq.symm Eq.symm) with rfl | hwo
      · rfl
      · exfalso; rw [← hwo] at hnotW; exact hnotW hwW
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  -- Helper: `(readersRest w).card - 1 ≤ F` for any `w ∈ W_const`:
  have hF_single : ∀ w ∈ W_const, (readersRest w).card - 1 ≤ F :=
    fun w hw => Finset.single_le_sum (f := fun z => (readersRest z).card - 1) (fun _ _ => Nat.zero_le _) hw
  have hF_pair : ∀ (w₁ w₂ : B2Wire 521 s), w₁ ∈ W_const → w₂ ∈ W_const → w₁ ≠ w₂ →
      ((readersRest w₁).card - 1) + ((readersRest w₂).card - 1) ≤ F := by
    intro w₁ w₂ hw₁ hw₂ hne
    have hsub : ({w₁, w₂} : Finset (B2Wire 521 s)) ⊆ W_const := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => (readersRest z).card - 1)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at hle; exact hle
  -- Note `h` NEVER reads `.input x`, `.input y` (by `N3` on `g₀`), `.gate g₁`, or `.gate g₂` (by `1c`):
  have hwh_not_xyg : otherWire46 (P.lines h) (.gate g₀) ∉
      ({.input x, .input y, .gate g₀, .gate g₁, .gate g₂, .gate h} : Finset (B2Wire 521 s)) := by
    obtain ⟨sh⟩ := b2_andGate_port_spec_46 P h (.gate g₀) (hnorm h).1 (hnorm h).2 hh_read
    have hwo_read : (P.lines h).left = otherWire46 (P.lines h) (.gate g₀) ∨
        (P.lines h).right = otherWire46 (P.lines h) (.gate g₀) := (sh.ports_iff _).mpr (Or.inr rfl)
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hx' | hy' | hg₀' | hg₁' | hg₂' | hh'
    · have hnx := hN3 g₀ h (.input x) (Or.inl hg₀_l) hh_read
      rw [hx'] at hwo_read; exact hwo_read.elim hnx.1 hnx.2
    · have hny := hN3 g₀ h (.input y) (Or.inr hg₀_r) hh_read
      rw [hy'] at hwo_read; exact hwo_read.elim hny.1 hny.2
    · exact sh.other_ne hg₀'
    · rw [hg₁'] at hwo_read; exact hnot_1c_1 ((honly_g₁ h).mp hwo_read).symm
    · rw [hg₂'] at hwo_read; exact hnot_1c_2 ((honly_g₂ h).mp hwo_read).symm
    · have hlt := sh.other_lt; rw [hh'] at hlt; exact lt_irrefl _ hlt
  -- Note `g₁` NEVER reads `.input y`, `.gate g₀`, `.gate g₁`, or `.gate g₂` (`1a`):
  have hw₁_not_base : otherWire46 (P.lines g₁) (.input x) ∉
      ({.input x, .input y, .gate g₀, .gate g₁, .gate g₂} : Finset (B2Wire 521 s)) := by
    obtain ⟨s1⟩ := b2_andGate_port_spec_46 P g₁ (.input x) (hnorm g₁).1 (hnorm g₁).2 hg₁_read
    have hwo_read : (P.lines g₁).left = otherWire46 (P.lines g₁) (.input x) ∨
        (P.lines g₁).right = otherWire46 (P.lines g₁) (.input x) := (s1.ports_iff _).mpr (Or.inr rfl)
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hx' | hy' | hg₀' | hg₁' | hg₂'
    · exact s1.other_ne hx'
    · rw [hy'] at hwo_read; exact hg₁_ne_g₂ ((honly_y g₁ hg₁_ne_g₀).mp hwo_read)
    · rw [hg₀'] at hwo_read; exact hh_ne_g₁ ((honly_g₀ g₁ hg₁_ne_g₀).mp hwo_read).symm
    · have hlt := s1.other_lt; rw [hg₁'] at hlt; exact lt_irrefl _ hlt
    · rw [hg₂'] at hwo_read; exact hnot_1a_2 ((honly_g₂ g₁).mp hwo_read).symm
  -- Symmetrically `g₂` NEVER reads `.input x`, `.gate g₀`, `.gate g₁` (`1a`), or `.gate g₂`:
  have hw₂_not_base : otherWire46 (P.lines g₂) (.input y) ∉
      ({.input x, .input y, .gate g₀, .gate g₁, .gate g₂} : Finset (B2Wire 521 s)) := by
    obtain ⟨s2⟩ := b2_andGate_port_spec_46 P g₂ (.input y) (hnorm g₂).1 (hnorm g₂).2 hg₂_read
    have hwo_read : (P.lines g₂).left = otherWire46 (P.lines g₂) (.input y) ∨
        (P.lines g₂).right = otherWire46 (P.lines g₂) (.input y) := (s2.ports_iff _).mpr (Or.inr rfl)
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hx' | hy' | hg₀' | hg₁' | hg₂'
    · rw [hx'] at hwo_read; exact hg₁_ne_g₂.symm ((honly_x g₂ hg₂_ne_g₀).mp hwo_read)
    · exact s2.other_ne hy'
    · rw [hg₀'] at hwo_read; exact hh_ne_g₂ ((honly_g₀ g₂ hg₂_ne_g₀).mp hwo_read).symm
    · rw [hg₁'] at hwo_read; exact hnot_1a_1 ((honly_g₁ g₂).mp hwo_read).symm
    · have hlt := s2.other_lt; rw [hg₂'] at hlt; exact lt_irrefl _ hlt
  have hh_W : (B2Wire.gate (n := 521) h) ∈ W_const :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hh_Ec))
  -- **Case 2: `E_const.card = 3` (`E_const = {g₁, g₂, h}`)**
  by_cases hEc3 : E_const.card = 3
  · have hEc_eq3 : ({g₁, g₂, h} : Finset (Fin s)) = E_const := by
      refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hg₁_ne_g₂, hh_ne_g₁.symm⟩),
            Finset.card_pair hh_ne_g₂.symm]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hW_eq6 : W_const = {.input x, .input y, .gate g₀, .gate g₁, .gate g₂, .gate h} := by
      change ({.input x, .input y, .gate g₀} : Finset (B2Wire 521 s)) ∪ E_const.image B2Wire.gate = _
      rw [← hEc_eq3, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
          Finset.insert_union, Finset.insert_union, Finset.singleton_union]
    have hg₁_dead : (B2Wire.gate (n := 521) g₁) ∈ W_dead := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hg₁_Ec)), ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨hu_rr, hu_Ec⟩
      rw [hrr_g₁, Finset.mem_singleton] at hu_rr; subst hu_rr
      rw [← hEc_eq3] at hu_Ec
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_Ec
      exact hu_Ec.elim hu₁_ne_g₁ (fun h2 => h2.elim hnot_1a_1 hnot_1c_1)
    have hg₂_dead : (B2Wire.gate (n := 521) g₂) ∈ W_dead := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hg₂_Ec)), ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨hu_rr, hu_Ec⟩
      rw [hrr_g₂, Finset.mem_singleton] at hu_rr; subst hu_rr
      rw [← hEc_eq3] at hu_Ec
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_Ec
      exact hu_Ec.elim hnot_1a_2 (fun h2 => h2.elim hu₂_ne_g₂ hnot_1c_2)
    have hh_in_B : h ∈ B := hmem_B_of_other_not_W h (.gate g₀) hh_Ec hh_read (by rw [hW_eq6]; exact hwh_not_xyg)
    by_cases hh_dead : (B2Wire.gate (n := 521) h) ∈ W_dead
    · have hWd3 : 3 ≤ W_dead.card := three_le_card_of_mem_46 hg₁_dead hg₂_dead hh_dead
        (fun h => hg₁_ne_g₂ (B2Wire.gate.inj h))
        (fun h => hh_ne_g₁.symm (B2Wire.gate.inj h))
        (fun h => hh_ne_g₂.symm (B2Wire.gate.inj h))
      omega
    · have hne_int : (readersRest (.gate h) ∩ E_const).Nonempty := by
        refine Finset.nonempty_of_ne_empty fun he => hh_dead (Finset.mem_filter.mpr ⟨hh_W, he⟩)
      obtain ⟨w_r, hw_r⟩ := hne_int
      rcases Finset.mem_inter.mp hw_r with ⟨hwr_rr, hwr_Ec⟩
      rw [← hEc_eq3] at hwr_Ec
      have hwr_ne_h : w_r ≠ h := fun heq => lt_irrefl _ (by
        have := hread_lt h w_r (Finset.mem_filter.mp hwr_rr).2; rw [heq] at this; exact this)
      by_cases hg₁_rh : g₁ ∈ readersRest (.gate h)
      · by_cases hg₂_rh : g₂ ∈ readersRest (.gate h)
        · -- Both `g₁` and `g₂` read `h`: by `hnot_1b_3`, `h` has a 3rd reader `r₃ ∉ {g₁, g₂}`!
          have hex3 : ∃ r₃ : Fin s,
              ((P.lines r₃).left = .gate h ∨ (P.lines r₃).right = .gate h) ∧ r₃ ≠ g₁ ∧ r₃ ≠ g₂ := by
            by_contra hall
            push Not at hall
            exact hnot_1b_3 ⟨(Finset.mem_filter.mp hg₁_rh).2, (Finset.mem_filter.mp hg₂_rh).2,
              fun r hr => Classical.or_iff_not_imp_left.mpr (hall r hr)⟩
          obtain ⟨r₃, hr₃_read, hr₃_ne1, hr₃_ne2⟩ := hex3
          have hr₃_rr : r₃ ∈ readersRest (.gate h) := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hr₃_read),
              Finset.mem_univ _⟩, hr₃_read⟩
          have hcard3 : 3 ≤ (readersRest (.gate h)).card :=
            three_le_card_of_mem_46 hg₁_rh hg₂_rh hr₃_rr hg₁_ne_g₂ hr₃_ne1.symm hr₃_ne2.symm
          have hF2 : 2 ≤ F := le_trans (by omega) (hF_single (.gate h) hh_W)
          have hB1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨h, hh_in_B⟩
          omega
        · -- `g₁` reads `h`, `g₂` does NOT read `h`: `g₂ ∈ B`, `{g₂, h} ⊆ B`, and `hnot_1b_1` gives `F ≥ 1`!
          have hg₂_in_B : g₂ ∈ B := hmem_B_of_other_not_W g₂ (.input y) hg₂_Ec hg₂_read (by
            rw [hW_eq6]; intro hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2 | h3 | h4 | h5 | h6
            · exact hw₂_not_base (by rw [h1]; simp)
            · exact hw₂_not_base (by rw [h2]; simp)
            · exact hw₂_not_base (by rw [h3]; simp)
            · exact hw₂_not_base (by rw [h4]; simp)
            · exact hw₂_not_base (by rw [h5]; simp)
            · obtain ⟨s2⟩ := b2_andGate_port_spec_46 P g₂ (.input y) (hnorm g₂).1 (hnorm g₂).2 hg₂_read
              have hhr : (P.lines g₂).left = .gate h ∨ (P.lines g₂).right = .gate h :=
                (s2.ports_iff (.gate h)).mpr (Or.inr h6.symm)
              exact hg₂_rh (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hg₂_ne_g₀, Finset.mem_univ _⟩, hhr⟩))
          obtain ⟨r₂, hr₂_read, hr₂_ne1⟩ := hnot_1b_1
          have hr₂_rr : r₂ ∈ readersRest (.gate h) := Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hr₂_read),
              Finset.mem_univ _⟩, hr₂_read⟩
          have hcard2 : 2 ≤ (readersRest (.gate h)).card :=
            two_le_card_of_mem_46 hg₁_rh hr₂_rr hr₂_ne1.symm
          have hF1 : 1 ≤ F := le_trans (by omega) (hF_single (.gate h) hh_W)
          have hB2 : 2 ≤ B.card := two_le_card_of_mem_46 hg₂_in_B hh_in_B hh_ne_g₂.symm
          omega
      · -- `g₁` does NOT read `h`, so `w_r = g₂ ∈ readersRest (.gate h)`: `g₁ ∈ B` and `hnot_1b_2` gives `F ≥ 1`!
        have hg₂_rh : g₂ ∈ readersRest (.gate h) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwr_Ec
          rcases hwr_Ec with rfl | rfl | rfl
          · exact absurd hwr_rr hg₁_rh
          · exact hwr_rr
          · exact absurd rfl hwr_ne_h
        have hg₁_in_B : g₁ ∈ B := hmem_B_of_other_not_W g₁ (.input x) hg₁_Ec hg₁_read (by
          rw [hW_eq6]; intro hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 | h5 | h6
          · exact hw₁_not_base (by rw [h1]; simp)
          · exact hw₁_not_base (by rw [h2]; simp)
          · exact hw₁_not_base (by rw [h3]; simp)
          · exact hw₁_not_base (by rw [h4]; simp)
          · exact hw₁_not_base (by rw [h5]; simp)
          · obtain ⟨s1⟩ := b2_andGate_port_spec_46 P g₁ (.input x) (hnorm g₁).1 (hnorm g₁).2 hg₁_read
            have hhr : (P.lines g₁).left = .gate h ∨ (P.lines g₁).right = .gate h :=
              (s1.ports_iff (.gate h)).mpr (Or.inr h6.symm)
            exact hg₁_rh (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hg₁_ne_g₀, Finset.mem_univ _⟩, hhr⟩))
        obtain ⟨r₁, hr₁_read, hr₁_ne2⟩ := hnot_1b_2
        have hr₁_rr : r₁ ∈ readersRest (.gate h) := Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hr₁_read),
            Finset.mem_univ _⟩, hr₁_read⟩
        have hcard2 : 2 ≤ (readersRest (.gate h)).card :=
          two_le_card_of_mem_46 hg₂_rh hr₁_rr hr₁_ne2.symm
        have hF1 : 1 ≤ F := le_trans (by omega) (hF_single (.gate h) hh_W)
        have hB2 : 2 ≤ B.card := two_le_card_of_mem_46 hg₁_in_B hh_in_B hh_ne_g₁.symm
        omega
  -- **Case 3: `E_const.card = 4` (`E_const = {g₁, g₂, h, v}`)**
  have hEc4 : E_const.card = 4 := by omega
  by_cases hWd2 : 2 ≤ W_dead.card
  · omega
  have hWd1 : W_dead.card = 1 := by omega
  have hWdead_eq : W_dead = {.gate v_max} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv_max_dead)
      (by rw [hWd1, Finset.card_singleton])).symm
  have hsub3 : ({g₁, g₂, h} : Finset (Fin s)) ⊆ E_const := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hsdiff_ne : (E_const \ {g₁, g₂, h}).Nonempty := by
    refine Finset.nonempty_of_ne_empty fun he => ?_
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hg₁_ne_g₂, hh_ne_g₁.symm⟩),
        Finset.card_pair hh_ne_g₂.symm] at hle
    omega
  obtain ⟨v, hv_sd⟩ := hsdiff_ne
  rcases Finset.mem_sdiff.mp hv_sd with ⟨hv_Ec, hv_not3⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not3
  change v ≠ g₁ ∧ v ≠ g₂ ∧ v ≠ h at hv_not3
  rcases hv_not3 with ⟨hv_ne_g₁, hv_ne_g₂, hv_ne_h⟩
  have hv_ne_g₀ : v ≠ g₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hv_Ec).1).1
  have hEc_eq4 : ({g₁, g₂, h, v} : Finset (Fin s)) = E_const := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hg₁_ne_g₂, hh_ne_g₁.symm, hv_ne_g₁.symm⟩),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hh_ne_g₂.symm, hv_ne_g₂.symm⟩),
          Finset.card_pair hv_ne_h.symm]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have hW_eq7 : W_const = {.input x, .input y, .gate g₀, .gate g₁, .gate g₂, .gate h, .gate v} := by
    change ({.input x, .input y, .gate g₀} : Finset (B2Wire 521 s)) ∪ E_const.image B2Wire.gate = _
    rw [← hEc_eq4, Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        Finset.insert_union, Finset.insert_union, Finset.singleton_union]
  have hv_W : (B2Wire.gate (n := 521) v) ∈ W_const :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hv_Ec))
  -- Every `z ∈ E_const` with `z ≠ v_max` has `(readersRest (.gate z) ∩ E_const).Nonempty`:
  have hlive_of_ne_max : ∀ z ∈ E_const, z ≠ v_max → (readersRest (.gate z) ∩ E_const).Nonempty := by
    intro z hz hne
    refine Finset.nonempty_of_ne_empty fun he => ?_
    have hm : (B2Wire.gate (n := 521) z) ∈ W_dead := Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hz)), he⟩
    rw [hWdead_eq, Finset.mem_singleton, B2Wire.gate.injEq] at hm
    exact hne hm
  -- Notice `.gate g₁` live ⇒ `u₁ = v`, and `.gate g₂` live ⇒ `u₂ = v`:
  have hu₁_eq_v : g₁ ≠ v_max → u₁ = v := by
    intro hne
    obtain ⟨w, hw⟩ := hlive_of_ne_max g₁ hg₁_Ec hne
    rcases Finset.mem_inter.mp hw with ⟨hw_rr, hw_Ec⟩
    rw [hrr_g₁, Finset.mem_singleton] at hw_rr; subst hw_rr
    rw [← hEc_eq4] at hw_Ec
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_Ec
    rcases hw_Ec with h1 | h2 | h3 | h4
    · exact absurd h1 hu₁_ne_g₁
    · exact absurd h2 hnot_1a_1
    · exact absurd h3 hnot_1c_1
    · exact h4
  have hu₂_eq_v : g₂ ≠ v_max → u₂ = v := by
    intro hne
    obtain ⟨w, hw⟩ := hlive_of_ne_max g₂ hg₂_Ec hne
    rcases Finset.mem_inter.mp hw with ⟨hw_rr, hw_Ec⟩
    rw [hrr_g₂, Finset.mem_singleton] at hw_rr; subst hw_rr
    rw [← hEc_eq4] at hw_Ec
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_Ec
    rcases hw_Ec with h1 | h2 | h3 | h4
    · exact absurd h1 hnot_1a_2
    · exact absurd h2 hu₂_ne_g₂
    · exact absurd h3 hnot_1c_2
    · exact h4
  have hv_max_mem4 : v_max = g₁ ∨ v_max = g₂ ∨ v_max = h ∨ v_max = v := by
    have hm := hv_max_Ec; rw [← hEc_eq4] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hv_max_mem4 with hmax1 | hmax2 | hmaxh | hmaxv
  · -- **Subcase 3a: `v_max = g₁`** (`g₂ < g₁`, `h < g₁`, `v < g₁`, `u₂ = v`, `v` reads `(g₂, h)`, `g₁` reads `v`)
    have hu₂v : u₂ = v := hu₂_eq_v (by rw [hmax1]; exact hg₁_ne_g₂.symm)
    have hv_reads_g₂ : (P.lines v).left = .gate g₂ ∨ (P.lines v).right = .gate g₂ := by
      rw [← hu₂v]; exact hu₂_read
    have hv_sc : isSymConst (S.env (.gate u₂)) = true := by
      rw [hu₂v]; exact (Finset.mem_filter.mp hv_Ec).2
    have hwo_v_W : otherWire46 (P.lines v) (.gate g₂) ∈ W_const := by
      rw [hW_iff, ← hu₂v]; exact hnot_casc_2 hv_sc
    obtain ⟨sv⟩ := b2_andGate_port_spec_46 P v (.gate g₂) (hnorm v).1 (hnorm v).2 hv_reads_g₂
    have hwo_v_read : (P.lines v).left = otherWire46 (P.lines v) (.gate g₂) ∨
        (P.lines v).right = otherWire46 (P.lines v) (.gate g₂) := (sv.ports_iff _).mpr (Or.inr rfl)
    have hwo_v_eq_h : otherWire46 (P.lines v) (.gate g₂) = .gate h := by
      rw [hW_eq7] at hwo_v_W
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwo_v_W
      rcases hwo_v_W with hx' | hy' | hg₀' | hg₁' | hg₂' | hh' | hv'
      · rw [hx'] at hwo_v_read; exact absurd ((honly_x v hv_ne_g₀).mp hwo_v_read) hv_ne_g₁
      · rw [hy'] at hwo_v_read; exact absurd ((honly_y v hv_ne_g₀).mp hwo_v_read) hv_ne_g₂
      · rw [hg₀'] at hwo_v_read; exact absurd ((honly_g₀ v hv_ne_g₀).mp hwo_v_read) hv_ne_h
      · have hlt := sv.other_lt; rw [hg₁'] at hlt; change g₁.val < v.val at hlt
        have hle := hv_max_ge v hv_Ec; rw [hmax1] at hle; omega
      · exact absurd hg₂' sv.other_ne
      · exact hh'
      · have hlt := sv.other_lt; rw [hv'] at hlt; exact absurd hlt (lt_irrefl _)
    have hv_reads_h : (P.lines v).left = .gate h ∨ (P.lines v).right = .gate h := by
      rw [hwo_v_eq_h] at hwo_v_read; exact hwo_v_read
    have hg₂_lt_v : g₂.val < v.val := hread_lt g₂ v hv_reads_g₂
    have hh_lt_v : h.val < v.val := hread_lt h v hv_reads_h
    -- `.gate v` is live, and the ONLY element of `{g₁, g₂, h, v}` with `.val > v.val` is `g₁`!
    obtain ⟨r_v, hrv⟩ := hlive_of_ne_max v hv_Ec (by rw [hmax1]; exact hv_ne_g₁)
    rcases Finset.mem_inter.mp hrv with ⟨hrv_rr, hrv_Ec⟩
    have hv_lt_rv : v.val < r_v.val := hread_lt v r_v (Finset.mem_filter.mp hrv_rr).2
    have hrv_eq_g₁ : r_v = g₁ := by
      rw [← hEc_eq4] at hrv_Ec
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrv_Ec
      rcases hrv_Ec with rfl | rfl | rfl | rfl <;> [rfl; omega; omega; omega]
    rw [hrv_eq_g₁] at hv_lt_rv hrv_rr
    -- By `(N3)` on `(g₂, v, .gate h)`, `g₂` CANNOT read `.gate h`!
    have hg₂_not_read_h : ¬ ((P.lines g₂).left = .gate h ∨ (P.lines g₂).right = .gate h) := by
      intro hgh
      have hn := hN3 g₂ v (.gate h) hgh hv_reads_g₂
      exact hv_reads_h.elim hn.1 hn.2
    have hg₂_in_B : g₂ ∈ B := hmem_B_of_other_not_W g₂ (.input y) hg₂_Ec hg₂_read (by
      rw [hW_eq7]; intro hm
      obtain ⟨s2⟩ := b2_andGate_port_spec_46 P g₂ (.input y) (hnorm g₂).1 (hnorm g₂).2 hg₂_read
      have hlt2 := s2.other_lt
      have h2r : (P.lines g₂).left = otherWire46 (P.lines g₂) (.input y) ∨
          (P.lines g₂).right = otherWire46 (P.lines g₂) (.input y) := (s2.ports_iff _).mpr (Or.inr rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hw₂_not_base (by rw [h1]; simp)
      · exact hw₂_not_base (by rw [h2]; simp)
      · exact hw₂_not_base (by rw [h3]; simp)
      · rw [h4] at hlt2; change g₁.val < g₂.val at hlt2; omega
      · exact hw₂_not_base (by rw [h5]; simp)
      · rw [h6] at h2r; exact hg₂_not_read_h h2r
      · rw [h7] at hlt2; change v.val < g₂.val at hlt2; omega)
    have hh_in_B : h ∈ B := hmem_B_of_other_not_W h (.gate g₀) hh_Ec hh_read (by
      rw [hW_eq7]; intro hm
      obtain ⟨sh⟩ := b2_andGate_port_spec_46 P h (.gate g₀) (hnorm h).1 (hnorm h).2 hh_read
      have hlth := sh.other_lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hwh_not_xyg (by rw [h1]; simp)
      · exact hwh_not_xyg (by rw [h2]; simp)
      · exact hwh_not_xyg (by rw [h3]; simp)
      · exact hwh_not_xyg (by rw [h4]; simp)
      · exact hwh_not_xyg (by rw [h5]; simp)
      · exact hwh_not_xyg (by rw [h6]; simp)
      · rw [h7] at hlth; change v.val < h.val at hlth; omega)
    have hB2 : 2 ≤ B.card := two_le_card_of_mem_46 hg₂_in_B hh_in_B hh_ne_g₂.symm
    -- By `hnot_G6p2` (with `u₂ = v`), either `h` has a reader `≠ v` or `v` has a reader `≠ g₁`:
    have hF1 : 1 ≤ F := by
      rw [hu₂v] at hnot_G6p2
      by_cases hall_h : ∀ r : Fin s, ((P.lines r).left = .gate h ∨ (P.lines r).right = .gate h) → r = v
      · have hex_rv : ∃ r : Fin s, ((P.lines r).left = .gate v ∨ (P.lines r).right = .gate v) ∧ r ≠ g₁ := by
          by_contra hno; push Not at hno; exact hnot_G6p2 ⟨hall_h, hno⟩
        obtain ⟨r, hrr, hr_ne⟩ := hex_rv
        have hc2 : 2 ≤ (readersRest (.gate v)).card := two_le_card_of_mem_46 hrv_rr
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate v (by rw [← h0]; exact hrr),
            Finset.mem_univ _⟩, hrr⟩) hr_ne.symm
        exact le_trans (by omega) (hF_single (.gate v) hv_W)
      · push Not at hall_h
        obtain ⟨r, hrr, hr_ne⟩ := hall_h
        have hc2 : 2 ≤ (readersRest (.gate h)).card := two_le_card_of_mem_46
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_g₀, Finset.mem_univ _⟩, hv_reads_h⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hrr),
            Finset.mem_univ _⟩, hrr⟩) hr_ne.symm
        exact le_trans (by omega) (hF_single (.gate h) hh_W)
    omega
  · -- **Subcase 3b: `v_max = g₂`** (100% symmetric to `v_max = g₁`)
    have hu₁v : u₁ = v := hu₁_eq_v (by rw [hmax2]; exact hg₁_ne_g₂)
    have hv_reads_g₁ : (P.lines v).left = .gate g₁ ∨ (P.lines v).right = .gate g₁ := by
      rw [← hu₁v]; exact hu₁_read
    have hv_sc : isSymConst (S.env (.gate u₁)) = true := by
      rw [hu₁v]; exact (Finset.mem_filter.mp hv_Ec).2
    have hwo_v_W : otherWire46 (P.lines v) (.gate g₁) ∈ W_const := by
      rw [hW_iff, ← hu₁v]; exact hnot_casc_1 hv_sc
    obtain ⟨sv⟩ := b2_andGate_port_spec_46 P v (.gate g₁) (hnorm v).1 (hnorm v).2 hv_reads_g₁
    have hwo_v_read : (P.lines v).left = otherWire46 (P.lines v) (.gate g₁) ∨
        (P.lines v).right = otherWire46 (P.lines v) (.gate g₁) := (sv.ports_iff _).mpr (Or.inr rfl)
    have hwo_v_eq_h : otherWire46 (P.lines v) (.gate g₁) = .gate h := by
      rw [hW_eq7] at hwo_v_W
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwo_v_W
      rcases hwo_v_W with hx' | hy' | hg₀' | hg₁' | hg₂' | hh' | hv'
      · rw [hx'] at hwo_v_read; exact absurd ((honly_x v hv_ne_g₀).mp hwo_v_read) hv_ne_g₁
      · rw [hy'] at hwo_v_read; exact absurd ((honly_y v hv_ne_g₀).mp hwo_v_read) hv_ne_g₂
      · rw [hg₀'] at hwo_v_read; exact absurd ((honly_g₀ v hv_ne_g₀).mp hwo_v_read) hv_ne_h
      · exact absurd hg₁' sv.other_ne
      · have hlt := sv.other_lt; rw [hg₂'] at hlt; change g₂.val < v.val at hlt
        have hle := hv_max_ge v hv_Ec; rw [hmax2] at hle; omega
      · exact hh'
      · have hlt := sv.other_lt; rw [hv'] at hlt; exact absurd hlt (lt_irrefl _)
    have hv_reads_h : (P.lines v).left = .gate h ∨ (P.lines v).right = .gate h := by
      rw [hwo_v_eq_h] at hwo_v_read; exact hwo_v_read
    have hg₁_lt_v : g₁.val < v.val := hread_lt g₁ v hv_reads_g₁
    have hh_lt_v : h.val < v.val := hread_lt h v hv_reads_h
    obtain ⟨r_v, hrv⟩ := hlive_of_ne_max v hv_Ec (by rw [hmax2]; exact hv_ne_g₂)
    rcases Finset.mem_inter.mp hrv with ⟨hrv_rr, hrv_Ec⟩
    have hv_lt_rv : v.val < r_v.val := hread_lt v r_v (Finset.mem_filter.mp hrv_rr).2
    have hrv_eq_g₂ : r_v = g₂ := by
      rw [← hEc_eq4] at hrv_Ec
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrv_Ec
      rcases hrv_Ec with rfl | rfl | rfl | rfl <;> [omega; rfl; omega; omega]
    rw [hrv_eq_g₂] at hv_lt_rv hrv_rr
    have hg₁_not_read_h : ¬ ((P.lines g₁).left = .gate h ∨ (P.lines g₁).right = .gate h) := by
      intro hgh
      have hn := hN3 g₁ v (.gate h) hgh hv_reads_g₁
      exact hv_reads_h.elim hn.1 hn.2
    have hg₁_in_B : g₁ ∈ B := hmem_B_of_other_not_W g₁ (.input x) hg₁_Ec hg₁_read (by
      rw [hW_eq7]; intro hm
      obtain ⟨s1⟩ := b2_andGate_port_spec_46 P g₁ (.input x) (hnorm g₁).1 (hnorm g₁).2 hg₁_read
      have hlt1 := s1.other_lt
      have h1r : (P.lines g₁).left = otherWire46 (P.lines g₁) (.input x) ∨
          (P.lines g₁).right = otherWire46 (P.lines g₁) (.input x) := (s1.ports_iff _).mpr (Or.inr rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hw₁_not_base (by rw [h1]; simp)
      · exact hw₁_not_base (by rw [h2]; simp)
      · exact hw₁_not_base (by rw [h3]; simp)
      · exact hw₁_not_base (by rw [h4]; simp)
      · rw [h5] at hlt1; change g₂.val < g₁.val at hlt1; omega
      · rw [h6] at h1r; exact hg₁_not_read_h h1r
      · rw [h7] at hlt1; change v.val < g₁.val at hlt1; omega)
    have hh_in_B : h ∈ B := hmem_B_of_other_not_W h (.gate g₀) hh_Ec hh_read (by
      rw [hW_eq7]; intro hm
      obtain ⟨sh⟩ := b2_andGate_port_spec_46 P h (.gate g₀) (hnorm h).1 (hnorm h).2 hh_read
      have hlth := sh.other_lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hwh_not_xyg (by rw [h1]; simp)
      · exact hwh_not_xyg (by rw [h2]; simp)
      · exact hwh_not_xyg (by rw [h3]; simp)
      · exact hwh_not_xyg (by rw [h4]; simp)
      · exact hwh_not_xyg (by rw [h5]; simp)
      · exact hwh_not_xyg (by rw [h6]; simp)
      · rw [h7] at hlth; change v.val < h.val at hlth; omega)
    have hB2 : 2 ≤ B.card := two_le_card_of_mem_46 hg₁_in_B hh_in_B hh_ne_g₁.symm
    have hF1 : 1 ≤ F := by
      rw [hu₁v] at hnot_G6p1
      by_cases hall_h : ∀ r : Fin s, ((P.lines r).left = .gate h ∨ (P.lines r).right = .gate h) → r = v
      · have hex_rv : ∃ r : Fin s, ((P.lines r).left = .gate v ∨ (P.lines r).right = .gate v) ∧ r ≠ g₂ := by
          by_contra hno; push Not at hno; exact hnot_G6p1 ⟨hall_h, hno⟩
        obtain ⟨r, hrr, hr_ne⟩ := hex_rv
        have hc2 : 2 ≤ (readersRest (.gate v)).card := two_le_card_of_mem_46 hrv_rr
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate v (by rw [← h0]; exact hrr),
            Finset.mem_univ _⟩, hrr⟩) hr_ne.symm
        exact le_trans (by omega) (hF_single (.gate v) hv_W)
      · push Not at hall_h
        obtain ⟨r, hrr, hr_ne⟩ := hall_h
        have hc2 : 2 ≤ (readersRest (.gate h)).card := two_le_card_of_mem_46
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_g₀, Finset.mem_univ _⟩, hv_reads_h⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hrr),
            Finset.mem_univ _⟩, hrr⟩) hr_ne.symm
        exact le_trans (by omega) (hF_single (.gate h) hh_W)
    omega
  · -- **Subcase 3c: `v_max = h`** (`u₁ = v`, `u₂ = v`, `g₁ < v < h`, `g₂ < v < h`, `h` reads `v`)
    have hu₁v : u₁ = v := hu₁_eq_v (by rw [hmaxh]; exact hh_ne_g₁.symm)
    have hu₂v : u₂ = v := hu₂_eq_v (by rw [hmaxh]; exact hh_ne_g₂.symm)
    have hv_reads_g₁ : (P.lines v).left = .gate g₁ ∨ (P.lines v).right = .gate g₁ := by
      rw [← hu₁v]; exact hu₁_read
    have hv_reads_g₂ : (P.lines v).left = .gate g₂ ∨ (P.lines v).right = .gate g₂ := by
      rw [← hu₂v]; exact hu₂_read
    have hg₁_lt_v : g₁.val < v.val := hread_lt g₁ v hv_reads_g₁
    have hg₂_lt_v : g₂.val < v.val := hread_lt g₂ v hv_reads_g₂
    obtain ⟨r_v, hrv⟩ := hlive_of_ne_max v hv_Ec (by rw [hmaxh]; exact hv_ne_h)
    rcases Finset.mem_inter.mp hrv with ⟨hrv_rr, hrv_Ec⟩
    have hv_lt_rv : v.val < r_v.val := hread_lt v r_v (Finset.mem_filter.mp hrv_rr).2
    have hrv_eq_h : r_v = h := by
      rw [← hEc_eq4] at hrv_Ec
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrv_Ec
      rcases hrv_Ec with rfl | rfl | rfl | rfl <;> [omega; omega; rfl; omega]
    rw [hrv_eq_h] at hv_lt_rv hrv_rr
    have hg₁_in_B : g₁ ∈ B := hmem_B_of_other_not_W g₁ (.input x) hg₁_Ec hg₁_read (by
      rw [hW_eq7]; intro hm
      obtain ⟨s1⟩ := b2_andGate_port_spec_46 P g₁ (.input x) (hnorm g₁).1 (hnorm g₁).2 hg₁_read
      have hlt1 := s1.other_lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hw₁_not_base (by rw [h1]; simp)
      · exact hw₁_not_base (by rw [h2]; simp)
      · exact hw₁_not_base (by rw [h3]; simp)
      · exact hw₁_not_base (by rw [h4]; simp)
      · exact hw₁_not_base (by rw [h5]; simp)
      · rw [h6] at hlt1; change h.val < g₁.val at hlt1; omega
      · rw [h7] at hlt1; change v.val < g₁.val at hlt1; omega)
    have hg₂_in_B : g₂ ∈ B := hmem_B_of_other_not_W g₂ (.input y) hg₂_Ec hg₂_read (by
      rw [hW_eq7]; intro hm
      obtain ⟨s2⟩ := b2_andGate_port_spec_46 P g₂ (.input y) (hnorm g₂).1 (hnorm g₂).2 hg₂_read
      have hlt2 := s2.other_lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hw₂_not_base (by rw [h1]; simp)
      · exact hw₂_not_base (by rw [h2]; simp)
      · exact hw₂_not_base (by rw [h3]; simp)
      · exact hw₂_not_base (by rw [h4]; simp)
      · exact hw₂_not_base (by rw [h5]; simp)
      · rw [h6] at hlt2; change h.val < g₂.val at hlt2; omega
      · rw [h7] at hlt2; change v.val < g₂.val at hlt2; omega)
    have hB2 : 2 ≤ B.card := two_le_card_of_mem_46 hg₁_in_B hg₂_in_B hg₁_ne_g₂
    have hex_rv : ∃ r : Fin s, ((P.lines r).left = .gate v ∨ (P.lines r).right = .gate v) ∧ r ≠ h := by
      by_contra hno; push Not at hno
      exact hnot_G6 ⟨hu₁v.trans hu₂v.symm, fun r hr => hno r (by rw [← hu₁v]; exact hr)⟩
    obtain ⟨r, hrr, hr_ne⟩ := hex_rv
    have hc2 : 2 ≤ (readersRest (.gate v)).card := two_le_card_of_mem_46 hrv_rr
      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate v (by rw [← h0]; exact hrr),
        Finset.mem_univ _⟩, hrr⟩) hr_ne.symm
    have hF1 : 1 ≤ F := le_trans (by omega) (hF_single (.gate v) hv_W)
    omega
  · -- **Subcase 3d: `v_max = v`** (`u₁ = v`, `u₂ = v`, `v` reads `(g₁, g₂)`, `h < v`, `g₁` or `g₂` reads `h`)
    have hu₁v : u₁ = v := hu₁_eq_v (by rw [hmaxv]; exact hv_ne_g₁.symm)
    have hu₂v : u₂ = v := hu₂_eq_v (by rw [hmaxv]; exact hv_ne_g₂.symm)
    have hv_reads_g₁ : (P.lines v).left = .gate g₁ ∨ (P.lines v).right = .gate g₁ := by
      rw [← hu₁v]; exact hu₁_read
    have hv_reads_g₂ : (P.lines v).left = .gate g₂ ∨ (P.lines v).right = .gate g₂ := by
      rw [← hu₂v]; exact hu₂_read
    have hg₁_lt_v : g₁.val < v.val := hread_lt g₁ v hv_reads_g₁
    have hg₂_lt_v : g₂.val < v.val := hread_lt g₂ v hv_reads_g₂
    have hh_le_v : h.val ≤ v.val := by have := hv_max_ge h hh_Ec; rwa [hmaxv] at this
    -- Since `v` reads `.gate g₁` and `.gate g₂` (`g₁ ≠ g₂`), `v` CANNOT read `.gate h`!
    have hv_not_read_h : ¬ ((P.lines v).left = .gate h ∨ (P.lines v).right = .gate h) := by
      obtain ⟨sv⟩ := b2_andGate_port_spec_46 P v (.gate g₁) (hnorm v).1 (hnorm v).2 hv_reads_g₁
      have hwo_g₂ : otherWire46 (P.lines v) (.gate g₁) = .gate g₂ := by
        rcases (sv.ports_iff (.gate g₂)).mp hv_reads_g₂ with heq | heq
        · exact absurd (B2Wire.gate.inj heq) hg₁_ne_g₂.symm
        · exact heq.symm
      intro hvh
      rcases (sv.ports_iff (.gate h)).mp hvh with heq | heq
      · exact hh_ne_g₁ (B2Wire.gate.inj heq)
      · rw [hwo_g₂] at heq; exact hh_ne_g₂ (B2Wire.gate.inj heq)
    have hh_in_B : h ∈ B := hmem_B_of_other_not_W h (.gate g₀) hh_Ec hh_read (by
      rw [hW_eq7]; intro hm
      obtain ⟨sh⟩ := b2_andGate_port_spec_46 P h (.gate g₀) (hnorm h).1 (hnorm h).2 hh_read
      have hlth := sh.other_lt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact hwh_not_xyg (by rw [h1]; simp)
      · exact hwh_not_xyg (by rw [h2]; simp)
      · exact hwh_not_xyg (by rw [h3]; simp)
      · exact hwh_not_xyg (by rw [h4]; simp)
      · exact hwh_not_xyg (by rw [h5]; simp)
      · exact hwh_not_xyg (by rw [h6]; simp)
      · rw [h7] at hlth; change v.val < h.val at hlth; omega)
    obtain ⟨w_r, hw_r⟩ := hlive_of_ne_max h hh_Ec (by rw [hmaxv]; exact hv_ne_h.symm)
    rcases Finset.mem_inter.mp hw_r with ⟨hwr_rr, hwr_Ec⟩
    rw [← hEc_eq4] at hwr_Ec
    have hwr_ne_h : w_r ≠ h := fun heq => lt_irrefl _ (by
      have := hread_lt h w_r (Finset.mem_filter.mp hwr_rr).2; rw [heq] at this; exact this)
    have hwr_ne_v : w_r ≠ v := fun heq => hv_not_read_h (by
      rw [← heq]; exact (Finset.mem_filter.mp hwr_rr).2)
    by_cases hg₁_rh : g₁ ∈ readersRest (.gate h)
    · by_cases hg₂_rh : g₂ ∈ readersRest (.gate h)
      · have hex3 : ∃ r₃ : Fin s,
            ((P.lines r₃).left = .gate h ∨ (P.lines r₃).right = .gate h) ∧ r₃ ≠ g₁ ∧ r₃ ≠ g₂ := by
          by_contra hall; push Not at hall
          exact hnot_1b_3 ⟨(Finset.mem_filter.mp hg₁_rh).2, (Finset.mem_filter.mp hg₂_rh).2,
            fun r hr => Classical.or_iff_not_imp_left.mpr (hall r hr)⟩
        obtain ⟨r₃, hr₃_read, hr₃_ne1, hr₃_ne2⟩ := hex3
        have hc3 : 3 ≤ (readersRest (.gate h)).card := three_le_card_of_mem_46 hg₁_rh hg₂_rh
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hr₃_read),
            Finset.mem_univ _⟩, hr₃_read⟩) hg₁_ne_g₂ hr₃_ne1.symm hr₃_ne2.symm
        have hF2 : 2 ≤ F := le_trans (by omega) (hF_single (.gate h) hh_W)
        have hB1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨h, hh_in_B⟩
        omega
      · have hg₂_in_B : g₂ ∈ B := hmem_B_of_other_not_W g₂ (.input y) hg₂_Ec hg₂_read (by
          rw [hW_eq7]; intro hm
          obtain ⟨s2⟩ := b2_andGate_port_spec_46 P g₂ (.input y) (hnorm g₂).1 (hnorm g₂).2 hg₂_read
          have hlt2 := s2.other_lt
          have h2r : (P.lines g₂).left = otherWire46 (P.lines g₂) (.input y) ∨
              (P.lines g₂).right = otherWire46 (P.lines g₂) (.input y) := (s2.ports_iff _).mpr (Or.inr rfl)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact hw₂_not_base (by rw [h1]; simp)
          · exact hw₂_not_base (by rw [h2]; simp)
          · exact hw₂_not_base (by rw [h3]; simp)
          · exact hw₂_not_base (by rw [h4]; simp)
          · exact hw₂_not_base (by rw [h5]; simp)
          · rw [h6] at h2r
            exact hg₂_rh (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hg₂_ne_g₀, Finset.mem_univ _⟩, h2r⟩)
          · rw [h7] at hlt2; change v.val < g₂.val at hlt2; omega)
        obtain ⟨r₂, hr₂_read, hr₂_ne1⟩ := hnot_1b_1
        have hc2 : 2 ≤ (readersRest (.gate h)).card := two_le_card_of_mem_46 hg₁_rh
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hr₂_read),
            Finset.mem_univ _⟩, hr₂_read⟩) hr₂_ne1.symm
        have hF1 : 1 ≤ F := le_trans (by omega) (hF_single (.gate h) hh_W)
        have hB2 : 2 ≤ B.card := two_le_card_of_mem_46 hg₂_in_B hh_in_B hh_ne_g₂.symm
        omega
    · have hg₂_rh : g₂ ∈ readersRest (.gate h) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwr_Ec
        rcases hwr_Ec with rfl | rfl | rfl | rfl
        · exact absurd hwr_rr hg₁_rh
        · exact hwr_rr
        · exact absurd rfl hwr_ne_h
        · exact absurd rfl hwr_ne_v
      have hg₁_in_B : g₁ ∈ B := hmem_B_of_other_not_W g₁ (.input x) hg₁_Ec hg₁_read (by
        rw [hW_eq7]; intro hm
        obtain ⟨s1⟩ := b2_andGate_port_spec_46 P g₁ (.input x) (hnorm g₁).1 (hnorm g₁).2 hg₁_read
        have hlt1 := s1.other_lt
        have h1r : (P.lines g₁).left = otherWire46 (P.lines g₁) (.input x) ∨
            (P.lines g₁).right = otherWire46 (P.lines g₁) (.input x) := (s1.ports_iff _).mpr (Or.inr rfl)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact hw₁_not_base (by rw [h1]; simp)
        · exact hw₁_not_base (by rw [h2]; simp)
        · exact hw₁_not_base (by rw [h3]; simp)
        · exact hw₁_not_base (by rw [h4]; simp)
        · exact hw₁_not_base (by rw [h5]; simp)
        · rw [h6] at h1r
          exact hg₁_rh (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hg₁_ne_g₀, Finset.mem_univ _⟩, h1r⟩)
        · rw [h7] at hlt1; change v.val < g₁.val at hlt1; omega)
      obtain ⟨r₁, hr₁_read, hr₁_ne2⟩ := hnot_1b_2
      have hc2 : 2 ≤ (readersRest (.gate h)).card := two_le_card_of_mem_46 hg₂_rh
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => hg₀_not_read_gate h (by rw [← h0]; exact hr₁_read),
          Finset.mem_univ _⟩, hr₁_read⟩) hr₁_ne2.symm
      have hF1 : 1 ≤ F := le_trans (by omega) (hF_single (.gate h) hh_W)
      have hB2 : 2 ≤ B.card := two_le_card_of_mem_46 hg₁_in_B hh_in_B hh_ne_g₁.symm
      omega

set_option maxHeartbeats 800000 in
/-- **Core `3.5`-Gates/Step All-AND Subcube Gate-Elimination Theorem (`7 * (U.card - 285) + 572 ≤ 2 * C.size`):**
For EVERY subcube `(U, bg)` of dimension `285 ≤ U.card` and EVERY zero-linear `C : B2Circuit 521 1`
computing `xor b isValidP521XBool521` on `(U, bg)`, `7 * (U.card - 285) + 572 ≤ 2 * C.size`! -/
theorem p521_subcube_allAnd_two_mul_size_ge :
    ∀ (s : ℕ) (U : Finset (Fin 521)) (bg : Fin 521 → Bool) (b : Bool) (C : B2Circuit 521 1),
      C.size = s →
      285 ≤ U.card →
      C.linearGateCount = 0 →
      (∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
        C.eval z 0 = xor b (isValidP521XBool521 z)) →
      7 * (U.card - 285) + 572 ≤ 2 * C.size := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih_s =>
      intro U bg b C hsz hU hlin hcomp
      -- Inner strong induction on `r = progWireRankSum C.program` for `(N3)` shared-wire rewiring,
      -- preceded by `(N1)` subcube simplification & `(N2)` dead-gate deletion!
      suffices hinner_r : ∀ (r : ℕ) (b : Bool) (C : B2Circuit 521 1),
          C.size = s →
          progWireRankSum C.program = r →
          C.linearGateCount = 0 →
          (∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
            C.eval z 0 = xor b (isValidP521XBool521 z)) →
          7 * (U.card - 285) + 572 ≤ 2 * s from
        hsz ▸ hinner_r (progWireRankSum C.program) b C hsz rfl hlin hcomp
      clear b C hsz hlin hcomp
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih_r =>
          intro b C hsz hr hlin hcomp
          -- **(N1) Syntactic & Subcube Normalization (`left ≠ right`, `isAndTypeB2Op`, inputs in `U`):**
          by_cases hN1 : ∀ u : Fin C.size,
              (C.program.lines u).left ≠ (C.program.lines u).right ∧
              isEssentialB2Op (C.program.lines u).op = true ∧
              (∀ a : Fin 521, (C.program.lines u).left = .input a → a ∈ U) ∧
              (∀ a : Fin 521, (C.program.lines u).right = .input a → a ∈ U)
          · -- All gates are `AND`-type because `C.linearGateCount = 0`!
            have hallAnd : ∀ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true := by
              intro u
              rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hN1 u).2.1 with hl | ha
              · exfalso
                have hm : u ∈ C.program.linearGates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
                have hpos : 0 < C.program.linearGateCount := Finset.card_pos.mpr ⟨u, hm⟩
                unfold B2Circuit.linearGateCount at hlin; omega
              · exact ha
            -- **(N2) Dead-Gate Deletion (`every non-output gate has ≥ 1 reader`):**
            by_cases hN2 : ∀ u : Fin C.size, C.outputs 0 = .gate u ∨
                ∃ v : Fin C.size, (C.program.lines v).left = .gate u ∨
                  (C.program.lines v).right = .gate u
            · -- **(N3) Shared-Wire Parent–Child Rewiring (`triangle-free DAG`!):**
              by_cases hN3 : ∀ (v u : Fin C.size) (w : B2Wire 521 C.size),
                  ((C.program.lines v).left = w ∨ (C.program.lines v).right = w) →
                  ((C.program.lines u).left = .gate v ∨ (C.program.lines u).right = .gate v) →
                  (C.program.lines u).left ≠ w ∧ (C.program.lines u).right ≠ w
              · -- **FULLY NORMALIZED `(N1) + (N2) + (N3)`!**
                have hbase := p521_subcube_base_size_and_output (by omega) b C hcomp
                have hCpos : 0 < C.size := by have := hbase.2.1; omega
                let g₀ : Fin C.size := ⟨0, hCpos⟩
                have hg₀_in : ∃ x y : Fin 521, x ∈ U ∧ y ∈ U ∧ x ≠ y ∧
                    (C.program.lines g₀).left = .input x ∧ (C.program.lines g₀).right = .input y := by
                  cases hl : (C.program.lines g₀).left with
                  | gate v => have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; simp [g₀, b2WireLt] at hlt
                  | input x =>
                      cases hr : (C.program.lines g₀).right with
                      | gate v => have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; simp [g₀, b2WireLt] at hlt
                      | input y =>
                          exact ⟨x, y, (hN1 g₀).2.2.1 x hl, (hN1 g₀).2.2.2 y hr,
                            fun h => (hN1 g₀).1 (by rw [hl, hr, h]), rfl, rfl⟩
                obtain ⟨x, y, hxU, hyU, hxy, hg₀_l, hg₀_r⟩ := hg₀_in
                obtain ⟨cL₀, cR₀, maj₀, hmin₀⟩ := andType_unique_minority_p6 (hallAnd g₀)
                obtain ⟨⟨g₁_ex, hg₁_ex_ne, hg₁_ex_r⟩, ⟨g₂_ex, hg₂_ex_ne, hg₂_ex_r⟩⟩ :=
                  b2_input_gate_both_fanout_ge_two_46 hU b C hcomp g₀ hxU hyU hxy hg₀_l hg₀_r (hallAnd g₀)
                -- Check `C.outputs 0 ≠ .gate g₀` (since fixing `x := cL₀` makes `g₀` constant!):
                have hg₀_not_out : C.outputs 0 ≠ .gate g₀ := by
                  intro ho
                  obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hxU cL₀ b C.program (C.outputs 0) hlin
                    (fun z hz _ => hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x cL₀ C.program
                  have ⟨_, hg₀_c⟩ := b2_const_ctrl_left_46 (b2FixOneInMap46 x cL₀) C.program g₀
                    (.input x) cL₀ maj₀ hg₀_l (andType_ctrl_left_p6 hmin₀) hx_c
                  rw [ho, hg₀_c] at hout_nc; cases hout_nc
                obtain ⟨h_ex, hh_ex_r⟩ := (hN2 g₀).resolve_left hg₀_not_out
                have hh_ex_ne_g₀ : h_ex ≠ g₀ := fun heq => by
                  subst heq
                  rcases hh_ex_r with hl | hr
                  · have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; exact lt_irrefl _ hlt
                  · have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; exact lt_irrefl _ hlt
                -- **Base Case `U.card = 285` (`3` gates `{g₀, g₁_ex, h_ex}` eliminated → `283 + 3 = 286 ≤ s`):**
                by_cases hU285 : U.card = 285
                · obtain ⟨_, b', C', hcons, _, hcomp'⟩ :=
                    b2_step_one_var_46 hU hxU cL₀ b C.program (C.outputs 0) hlin (fun z hz _ => hcomp z hz)
                  let S := b2SimplifyProgram (b2FixOneInMap46 x cL₀) C.program
                  change C'.size + S.eliminated.card = C.size at hcons
                  have hx_c : S.env (.input x) = .const cL₀ := b2_fixOne_const_46 x cL₀ C.program
                  obtain ⟨hg₀_el, hg₀_c⟩ := b2_const_ctrl_left_46 (b2FixOneInMap46 x cL₀) C.program g₀
                    (.input x) cL₀ maj₀ hg₀_l (andType_ctrl_left_p6 hmin₀) hx_c
                  have hg₁_el : g₁_ex ∈ S.eliminated :=
                    b2_elim_of_const_wire_46 _ C.program g₁_ex (.input x) cL₀ hg₁_ex_r hx_c
                  have hh_el : h_ex ∈ S.eliminated :=
                    b2_elim_of_const_wire_46 _ C.program h_ex (.gate g₀) maj₀ hh_ex_r hg₀_c
                  have hh_ne_g₁ : h_ex ≠ g₁_ex := fun heq => by
                    subst heq
                    have hnx := hN3 g₀ h_ex (.input x) (Or.inl hg₀_l) hh_ex_r
                    exact hg₁_ex_r.elim hnx.1 hnx.2
                  have h3 : 3 ≤ S.eliminated.card :=
                    three_le_card_of_mem_46 hg₀_el hg₁_el hh_el hg₁_ex_ne.symm hh_ex_ne_g₀.symm hh_ne_g₁.symm
                  have hU_er_card : (U.erase x).card = 284 := by
                    rw [Finset.card_erase_of_mem hxU]; omega
                  have h283 : 283 ≤ C'.size := by
                    have hb284 := (p521_subcube_base_size_and_output (by omega) b' C' hcomp').2.1
                    omega
                  omega
                -- **Inductive Step `286 ≤ U.card`:**
                have hU286 : 286 ≤ U.card := by omega
                -- Uniform 1-variable `≥ 4`-elimination win helper:
                have hwin_1var : ∀ (z_in : Fin 521) (_ : z_in ∈ U) (val : Bool)
                    (Q : B2Program 521 C.size),
                    Q.linearGateCount = 0 →
                    (∀ z : Fin 521 → Bool, OnSubcube521 U bg z → z z_in = val →
                      Q.trace z (C.outputs 0) = xor b (isValidP521XBool521 z)) →
                    4 ≤ (b2SimplifyProgram (b2FixOneInMap46 z_in val) Q).eliminated.card →
                    7 * (U.card - 285) + 572 ≤ 2 * s := by
                  intro z_in hzU val Q hQlin hQcomp h4
                  obtain ⟨_, b', C', hcons, hC'lin, hC'comp⟩ :=
                    b2_step_one_var_46 hU hzU val b Q (C.outputs 0) hQlin hQcomp
                  have hU_er_card : (U.erase z_in).card = U.card - 1 := Finset.card_erase_of_mem hzU
                  have hih := ih_s C'.size (by omega) (U.erase z_in) (Function.update bg z_in val)
                    b' C' rfl (by omega) hC'lin hC'comp
                  omega
                -- **Branch B1a: `fanout(x) ≥ 3` (∃ `g₁' ≠ g₀, g₁' ≠ g₁_ex` reading `.input x`)**
                by_cases hB1x : ∃ g₁' : Fin C.size, g₁' ≠ g₀ ∧ g₁' ≠ g₁_ex ∧
                    ((C.program.lines g₁').left = .input x ∨ (C.program.lines g₁').right = .input x)
                · obtain ⟨g₁', hg₁'0, hg₁'1, hg₁'r⟩ := hB1x
                  apply hwin_1var x hxU cL₀ C.program hlin (fun z hz _ => hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x cL₀ C.program
                  obtain ⟨hg₀_el, hg₀_c⟩ := b2_const_ctrl_left_46 _ C.program g₀ (.input x) cL₀ maj₀
                    hg₀_l (andType_ctrl_left_p6 hmin₀) hx_c
                  have hg₁_el := b2_elim_of_const_wire_46 _ C.program g₁_ex (.input x) cL₀ hg₁_ex_r hx_c
                  have hg₁'_el := b2_elim_of_const_wire_46 _ C.program g₁' (.input x) cL₀ hg₁'r hx_c
                  have hh_el := b2_elim_of_const_wire_46 _ C.program h_ex (.gate g₀) maj₀ hh_ex_r hg₀_c
                  have hnx := hN3 g₀ h_ex (.input x) (Or.inl hg₀_l) hh_ex_r
                  exact four_le_card_of_mem_46 hg₀_el hg₁_el hg₁'_el hh_el
                    hg₁_ex_ne.symm hg₁'0.symm hh_ex_ne_g₀.symm hg₁'1.symm
                    (fun heq => by subst heq; exact hg₁_ex_r.elim hnx.1 hnx.2)
                    (fun heq => by subst heq; exact hg₁'r.elim hnx.1 hnx.2)
                -- **Branch B1b: `fanout(y) ≥ 3`**
                by_cases hB1y : ∃ g₂' : Fin C.size, g₂' ≠ g₀ ∧ g₂' ≠ g₂_ex ∧
                    ((C.program.lines g₂').left = .input y ∨ (C.program.lines g₂').right = .input y)
                · obtain ⟨g₂', hg₂'0, hg₂'2, hg₂'r⟩ := hB1y
                  apply hwin_1var y hyU cR₀ C.program hlin (fun z hz _ => hcomp z hz)
                  have hy_c := b2_fixOne_const_46 y cR₀ C.program
                  obtain ⟨hg₀_el, hg₀_c⟩ := b2_const_ctrl_right_46 _ C.program g₀ (.input y) cR₀ maj₀
                    hg₀_r (andType_ctrl_right_p6 hmin₀) hy_c
                  have hg₂_el := b2_elim_of_const_wire_46 _ C.program g₂_ex (.input y) cR₀ hg₂_ex_r hy_c
                  have hg₂'_el := b2_elim_of_const_wire_46 _ C.program g₂' (.input y) cR₀ hg₂'r hy_c
                  have hh_el := b2_elim_of_const_wire_46 _ C.program h_ex (.gate g₀) maj₀ hh_ex_r hg₀_c
                  have hny := hN3 g₀ h_ex (.input y) (Or.inr hg₀_r) hh_ex_r
                  exact four_le_card_of_mem_46 hg₀_el hg₂_el hg₂'_el hh_el
                    hg₂_ex_ne.symm hg₂'0.symm hh_ex_ne_g₀.symm hg₂'2.symm
                    (fun heq => by subst heq; exact hg₂_ex_r.elim hny.1 hny.2)
                    (fun heq => by subst heq; exact hg₂'r.elim hny.1 hny.2)
                -- **Branch B1c: `fanout(g₀) ≥ 2`**
                by_cases hB1g₀ : ∃ h' : Fin C.size, h' ≠ h_ex ∧
                    ((C.program.lines h').left = .gate g₀ ∨ (C.program.lines h').right = .gate g₀)
                · obtain ⟨h', hh'h, hh'r⟩ := hB1g₀
                  have hh'0 : h' ≠ g₀ := fun heq => by
                    subst heq
                    rcases hh'r with hl | hr
                    · have hlt := C.program.lines_left_lt g₀; rw [hl] at hlt; exact lt_irrefl _ hlt
                    · have hlt := C.program.lines_right_lt g₀; rw [hr] at hlt; exact lt_irrefl _ hlt
                  apply hwin_1var x hxU cL₀ C.program hlin (fun z hz _ => hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x cL₀ C.program
                  obtain ⟨hg₀_el, hg₀_c⟩ := b2_const_ctrl_left_46 _ C.program g₀ (.input x) cL₀ maj₀
                    hg₀_l (andType_ctrl_left_p6 hmin₀) hx_c
                  have hg₁_el := b2_elim_of_const_wire_46 _ C.program g₁_ex (.input x) cL₀ hg₁_ex_r hx_c
                  have hh_el := b2_elim_of_const_wire_46 _ C.program h_ex (.gate g₀) maj₀ hh_ex_r hg₀_c
                  have hh'_el := b2_elim_of_const_wire_46 _ C.program h' (.gate g₀) maj₀ hh'r hg₀_c
                  have hnx1 := hN3 g₀ h_ex (.input x) (Or.inl hg₀_l) hh_ex_r
                  have hnx2 := hN3 g₀ h' (.input x) (Or.inl hg₀_l) hh'r
                  exact four_le_card_of_mem_46 hg₀_el hg₁_el hh_el hh'_el
                    hg₁_ex_ne.symm hh_ex_ne_g₀.symm hh'0.symm
                    (fun heq => by subst heq; exact hg₁_ex_r.elim hnx1.1 hnx1.2)
                    (fun heq => by subst heq; exact hg₁_ex_r.elim hnx2.1 hnx2.2) hh'h.symm
                -- Now `g₁ := g₁_ex`, `g₂ := g₂_ex`, `h := h_ex` are the UNIQUE other readers of `x, y, g₀`!
                push Not at hB1x hB1y hB1g₀
                set g₁ := g₁_ex
                set g₂ := g₂_ex
                set h := h_ex
                have honly_x : ∀ u : Fin C.size, u ≠ g₀ →
                    (((C.program.lines u).left = .input x ∨ (C.program.lines u).right = .input x) ↔ u = g₁) :=
                  fun u hu0 => ⟨fun hr => Classical.byContradiction fun hne => by
                    rcases hB1x u hu0 hne with ⟨h1, h2⟩; exact hr.elim h1 h2,
                    fun heq => by rw [heq]; exact hg₁_ex_r⟩
                have honly_y : ∀ u : Fin C.size, u ≠ g₀ →
                    (((C.program.lines u).left = .input y ∨ (C.program.lines u).right = .input y) ↔ u = g₂) :=
                  fun u hu0 => ⟨fun hr => Classical.byContradiction fun hne => by
                    rcases hB1y u hu0 hne with ⟨h1, h2⟩; exact hr.elim h1 h2,
                    fun heq => by rw [heq]; exact hg₂_ex_r⟩
                have honly_g₀ : ∀ u : Fin C.size, u ≠ g₀ →
                    (((C.program.lines u).left = .gate g₀ ∨ (C.program.lines u).right = .gate g₀) ↔ u = h) :=
                  fun u _ => ⟨fun hr => Classical.byContradiction fun hne => by
                    rcases hB1g₀ u hne with ⟨h1, h2⟩; exact hr.elim h1 h2,
                    fun heq => by rw [heq]; exact hh_ex_r⟩
                have hh_ne_g₁ : h ≠ g₁ := fun heq => by
                  have hnx := hN3 g₀ h (.input x) (Or.inl hg₀_l) hh_ex_r
                  rw [heq] at hnx; exact hg₁_ex_r.elim hnx.1 hnx.2
                have hh_ne_g₂ : h ≠ g₂ := fun heq => by
                  have hny := hN3 g₀ h (.input y) (Or.inr hg₀_r) hh_ex_r
                  rw [heq] at hny; exact hg₂_ex_r.elim hny.1 hny.2
                have hg₀_lt_g₁ : g₀.val < g₁.val := Nat.pos_of_ne_zero fun h0 => hg₁_ex_ne (Fin.ext h0)
                have hg₀_lt_g₂ : g₀.val < g₂.val := Nat.pos_of_ne_zero fun h0 => hg₂_ex_ne (Fin.ext h0)
                have hg₁_not_read_g₀ : (C.program.lines g₁).left ≠ .gate g₀ ∧
                    (C.program.lines g₁).right ≠ .gate g₀ := by
                  constructor <;> intro hr
                  · exact hh_ne_g₁ ((honly_g₀ g₁ hg₁_ex_ne).mp (Or.inl hr)).symm
                  · exact hh_ne_g₁ ((honly_g₀ g₁ hg₁_ex_ne).mp (Or.inr hr)).symm
                have hg₂_not_read_g₀ : (C.program.lines g₂).left ≠ .gate g₀ ∧
                    (C.program.lines g₂).right ≠ .gate g₀ := by
                  constructor <;> intro hr
                  · exact hh_ne_g₂ ((honly_g₀ g₂ hg₂_ex_ne).mp (Or.inl hr)).symm
                  · exact hh_ne_g₂ ((honly_g₀ g₂ hg₂_ex_ne).mp (Or.inr hr)).symm
                -- **Branch B2: `g₁ = g₂` (both read `{.input x, .input y}`)**
                by_cases hB2 : g₁ = g₂
                · obtain ⟨s1⟩ := b2_andGate_port_spec_46 C.program g₁ (.input x)
                    (hN1 g₁).1 (hallAnd g₁) hg₁_ex_r
                  have hwo_y : otherWire46 (C.program.lines g₁) (.input x) = .input y := by
                    have hyr : (C.program.lines g₁).left = .input y ∨
                        (C.program.lines g₁).right = .input y := by rw [hB2]; exact hg₂_ex_r
                    rcases (s1.ports_iff (.input y)).mp hyr with heq | heq
                    · exact absurd (B2Wire.input.inj heq) hxy.symm
                    · exact heq.symm
                  have hg₁_ev : ∀ z : Fin 521 → Bool, C.program.eval z g₁ = s1.ordOp (z x) (z y) := by
                    intro z; have h := s1.eval_ord z; rwa [hwo_y] at h
                  have honly_x2 : ∀ u : Fin C.size, u ≠ g₀ → u ≠ g₁ →
                      (C.program.lines u).left ≠ .input x ∧ (C.program.lines u).right ≠ .input x :=
                    fun u hu0 hu1 => ⟨fun hl => hu1 ((honly_x u hu0).mp (Or.inl hl)),
                                      fun hr => hu1 ((honly_x u hu0).mp (Or.inr hr))⟩
                  have honly_y2 : ∀ u : Fin C.size, u ≠ g₀ → u ≠ g₁ →
                      (C.program.lines u).left ≠ .input y ∧ (C.program.lines u).right ≠ .input y :=
                    fun u hu0 hu1 => ⟨fun hl => hu1 (((honly_y u hu0).mp (Or.inl hl)).trans hB2.symm),
                                      fun hr => hu1 (((honly_y u hu0).mp (Or.inr hr)).trans hB2.symm)⟩
                  rcases andType_pair_const_or_diag (hallAnd g₀) s1.ordOp_and with
                    ⟨hd0, hd1⟩ | ⟨ha0, ha1⟩ | ⟨v, c₀, c₁, hc₀, hc₁⟩ | ⟨v, c₀, c₁, hc₀, hc₁⟩
                  · exact False.elim (b2_same_pair_no_diag_inv_46 hU b C hcomp g₀ g₁ hxU hyU hxy
                      hg₀_l hg₀_r s1.ordOp hg₁_ev honly_x2 honly_y2 (false, false) (true, true)
                      (by decide) hd0 hd1)
                  · exact False.elim (b2_same_pair_no_diag_inv_46 hU b C hcomp g₀ g₁ hxU hyU hxy
                      hg₀_l hg₀_r s1.ordOp hg₁_ev honly_x2 honly_y2 (false, true) (true, false)
                      (by decide) ha0 ha1)
                  · apply hwin_1var x hxU v C.program hlin (fun z hz _ => hcomp z hz)
                    obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hxU v b C.program (C.outputs 0) hlin
                      (fun z hz _ => hcomp z hz)
                    have hx_c := b2_fixOne_const_46 x v C.program
                    obtain ⟨_, hg₀_c⟩ := b2_const_ctrl_left_46 _ C.program g₀ (.input x) v c₀ hg₀_l hc₀ hx_c
                    have hv_eq_s1 : v = s1.ctrlVal ∧ c₁ = s1.majVal := by
                      by_cases hveq : v = s1.ctrlVal
                      · subst hveq
                        let z₀ : Fin 521 → Bool := fun _ => s1.ctrlVal
                        have hev1 := s1.eval_ctrl z₀ rfl
                        have hev2 := hg₁_ev z₀
                        dsimp only [z₀] at hev2
                        rw [hc₁] at hev2; exact ⟨rfl, hev2.symm.trans hev1⟩
                      · exfalso
                        have hvnc : v = !s1.ctrlVal := bool_eq_not_of_ne_46 hveq
                        subst hvnc
                        let zf := Function.update (Function.update (fun _ : Fin 521 => false) x (!s1.ctrlVal)) y false
                        let zt := Function.update (Function.update (fun _ : Fin 521 => false) x (!s1.ctrlVal)) y true
                        have hzf_x : zf x = !s1.ctrlVal := by
                          dsimp only [zf]; rw [Function.update_of_ne hxy, Function.update_self]
                        have hzf_y : zf y = false := by
                          dsimp only [zf]; rw [Function.update_self]
                        have hzt_x : zt x = !s1.ctrlVal := by
                          dsimp only [zt]; rw [Function.update_of_ne hxy, Function.update_self]
                        have hzt_y : zt y = true := by
                          dsimp only [zt]; rw [Function.update_self]
                        have hp_f := s1.eval_pass zf (by rw [B2Program.trace_input, hzf_x])
                        have hp_t := s1.eval_pass zt (by rw [B2Program.trace_input, hzt_x])
                        have ho_f := hg₁_ev zf; have ho_t := hg₁_ev zt
                        rw [hwo_y, B2Program.trace_input, hzf_y] at hp_f
                        rw [hwo_y, B2Program.trace_input, hzt_y] at hp_t
                        rw [hzf_x, hzf_y, hc₁] at ho_f
                        rw [hzt_x, hzt_y, hc₁] at ho_t
                        have h4 := (hp_f.symm.trans ho_f).trans (ho_t.symm.trans hp_t)
                        cases hpn : s1.passNeg <;> rw [hpn] at h4 <;> cases h4
                    have hg₁_c : (b2SimplifyProgram (b2FixOneInMap46 x v) C.program).env (.gate g₁) = .const c₁ := by
                      rw [hv_eq_s1.2]; exact (s1.sym_ctrl _ (by rw [← hv_eq_s1.1]; exact hx_c)).2
                    exact b2_four_elim_of_two_nonadj_const_46 C.program (C.outputs 0) hN2 _ hout_nc
                      g₀ g₁ hg₀_lt_g₁ hg₁_not_read_g₀ c₀ c₁ hg₀_c hg₁_c
                  · apply hwin_1var y hyU v C.program hlin (fun z hz _ => hcomp z hz)
                    obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hyU v b C.program (C.outputs 0) hlin
                      (fun z hz _ => hcomp z hz)
                    have hy_c := b2_fixOne_const_46 y v C.program
                    obtain ⟨_, hg₀_c⟩ := b2_const_ctrl_right_46 _ C.program g₀ (.input y) v c₀ hg₀_r hc₀ hy_c
                    obtain ⟨s1y⟩ := b2_andGate_port_spec_46 C.program g₁ (.input y)
                      (hN1 g₁).1 (hallAnd g₁) (by rw [hB2]; exact hg₂_ex_r)
                    have hwo_x : otherWire46 (C.program.lines g₁) (.input y) = .input x := by
                      rcases (s1y.ports_iff (.input x)).mp hg₁_ex_r with heq | heq
                      · exact absurd (B2Wire.input.inj heq) hxy
                      · exact heq.symm
                    have hv_eq_s1y : v = s1y.ctrlVal ∧ c₁ = s1y.majVal := by
                      by_cases hveq : v = s1y.ctrlVal
                      · subst hveq
                        let z₀ : Fin 521 → Bool := fun _ => s1y.ctrlVal
                        have hev1 := s1y.eval_ctrl z₀ rfl
                        have hev2 := hg₁_ev z₀
                        dsimp only [z₀] at hev2
                        rw [hc₁] at hev2; exact ⟨rfl, hev2.symm.trans hev1⟩
                      · exfalso
                        have hvnc : v = !s1y.ctrlVal := bool_eq_not_of_ne_46 hveq
                        subst hvnc
                        let zf := Function.update (Function.update (fun _ : Fin 521 => false) y (!s1y.ctrlVal)) x false
                        let zt := Function.update (Function.update (fun _ : Fin 521 => false) y (!s1y.ctrlVal)) x true
                        have hzf_y : zf y = !s1y.ctrlVal := by
                          dsimp only [zf]; rw [Function.update_of_ne hxy.symm, Function.update_self]
                        have hzf_x : zf x = false := by
                          dsimp only [zf]; rw [Function.update_self]
                        have hzt_y : zt y = !s1y.ctrlVal := by
                          dsimp only [zt]; rw [Function.update_of_ne hxy.symm, Function.update_self]
                        have hzt_x : zt x = true := by
                          dsimp only [zt]; rw [Function.update_self]
                        have hp_f := s1y.eval_pass zf (by rw [B2Program.trace_input, hzf_y])
                        have hp_t := s1y.eval_pass zt (by rw [B2Program.trace_input, hzt_y])
                        have ho_f := hg₁_ev zf; have ho_t := hg₁_ev zt
                        rw [hwo_x, B2Program.trace_input, hzf_x] at hp_f
                        rw [hwo_x, B2Program.trace_input, hzt_x] at hp_t
                        rw [hzf_x, hzf_y, hc₁] at ho_f
                        rw [hzt_x, hzt_y, hc₁] at ho_t
                        have h4 := (hp_f.symm.trans ho_f).trans (ho_t.symm.trans hp_t)
                        cases hpn : s1y.passNeg <;> rw [hpn] at h4 <;> cases h4
                    have hg₁_c : (b2SimplifyProgram (b2FixOneInMap46 y v) C.program).env (.gate g₁) = .const c₁ := by
                      rw [hv_eq_s1y.2]; exact (s1y.sym_ctrl _ (by rw [← hv_eq_s1y.1]; exact hy_c)).2
                    exact b2_four_elim_of_two_nonadj_const_46 C.program (C.outputs 0) hN2 _ hout_nc
                      g₀ g₁ hg₀_lt_g₁ hg₁_not_read_g₀ c₀ c₁ hg₀_c hg₁_c
                -- Now `g₁ ≠ g₂`! Extract port specs for `(g₁, .input x)`, `(g₂, .input y)`, `(h, .gate g₀)`:
                obtain ⟨s1⟩ := b2_andGate_port_spec_46 C.program g₁ (.input x) (hN1 g₁).1 (hallAnd g₁) hg₁_ex_r
                obtain ⟨s2⟩ := b2_andGate_port_spec_46 C.program g₂ (.input y) (hN1 g₂).1 (hallAnd g₂) hg₂_ex_r
                obtain ⟨sh⟩ := b2_andGate_port_spec_46 C.program h (.gate g₀) (hN1 h).1 (hallAnd h) hh_ex_r
                -- **Branch B3B: `s1.ctrlVal = cL₀` OR `s2.ctrlVal = cR₀`**
                by_cases hB3Bx : s1.ctrlVal = cL₀
                · apply hwin_1var x hxU cL₀ C.program hlin (fun z hz _ => hcomp z hz)
                  obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hxU cL₀ b C.program (C.outputs 0) hlin
                    (fun z hz _ => hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x cL₀ C.program
                  obtain ⟨_, hg₀_c⟩ := b2_const_ctrl_left_46 _ C.program g₀ (.input x) cL₀ maj₀
                    hg₀_l (andType_ctrl_left_p6 hmin₀) hx_c
                  have hg₁_c := (s1.sym_ctrl _ (by rw [hB3Bx]; exact hx_c)).2
                  exact b2_four_elim_of_two_nonadj_const_46 C.program (C.outputs 0) hN2 _ hout_nc
                    g₀ g₁ hg₀_lt_g₁ hg₁_not_read_g₀ maj₀ s1.majVal hg₀_c hg₁_c
                by_cases hB3By : s2.ctrlVal = cR₀
                · apply hwin_1var y hyU cR₀ C.program hlin (fun z hz _ => hcomp z hz)
                  obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hyU cR₀ b C.program (C.outputs 0) hlin
                    (fun z hz _ => hcomp z hz)
                  have hy_c := b2_fixOne_const_46 y cR₀ C.program
                  obtain ⟨_, hg₀_c⟩ := b2_const_ctrl_right_46 _ C.program g₀ (.input y) cR₀ maj₀
                    hg₀_r (andType_ctrl_right_p6 hmin₀) hy_c
                  have hg₂_c := (s2.sym_ctrl _ (by rw [hB3By]; exact hy_c)).2
                  exact b2_four_elim_of_two_nonadj_const_46 C.program (C.outputs 0) hN2 _ hout_nc
                    g₀ g₂ hg₀_lt_g₂ hg₂_not_read_g₀ maj₀ s2.majVal hg₀_c hg₂_c
                -- **Branch B3C: `sh.ctrlVal = maj₀` (`x := cL₀` makes `g₀` and `h` constant + eliminates `g₁`)**
                by_cases hB3C : sh.ctrlVal = maj₀
                · apply hwin_1var x hxU cL₀ C.program hlin (fun z hz _ => hcomp z hz)
                  obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hxU cL₀ b C.program (C.outputs 0) hlin
                    (fun z hz _ => hcomp z hz)
                  let S := b2SimplifyProgram (b2FixOneInMap46 x cL₀) C.program
                  have hx_c : S.env (.input x) = .const cL₀ := b2_fixOne_const_46 x cL₀ C.program
                  obtain ⟨hg₀_el, hg₀_c⟩ := b2_const_ctrl_left_46 _ C.program g₀ (.input x) cL₀ maj₀
                    hg₀_l (andType_ctrl_left_p6 hmin₀) hx_c
                  obtain ⟨hh_el, hh_c⟩ := sh.sym_ctrl _ (by rw [hB3C]; exact hg₀_c)
                  have hg₁_el := b2_elim_of_const_wire_46 _ C.program g₁ (.input x) cL₀ hg₁_ex_r hx_c
                  have hh_not_out : C.outputs 0 ≠ .gate h := fun ho => by rw [ho, hh_c] at hout_nc; cases hout_nc
                  obtain ⟨rh, hrh⟩ := (hN2 h).resolve_left hh_not_out
                  have hh_lt_rh : h.val < rh.val := by
                    rcases hrh with hl | hr
                    · have hlt := C.program.lines_left_lt rh; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt rh; rw [hr] at hlt; exact hlt
                  have hg₀_lt_h : g₀.val < h.val := Nat.pos_of_ne_zero fun h0 => hh_ex_ne_g₀ (Fin.ext h0)
                  have hrh_el := b2_elim_of_const_wire_46 _ C.program rh (.gate h) sh.majVal hrh hh_c
                  by_cases hrh1 : rh = g₁
                  · subst hrh1
                    -- `g₁` reads `.input x = .const cL₀` AND `.gate h = .const sh.majVal`, so `g₁` is ALSO constant!
                    have hboth : (S.env (C.program.lines g₁).left = .const cL₀ ∧ S.env (C.program.lines g₁).right = .const sh.majVal) ∨
                        (S.env (C.program.lines g₁).left = .const sh.majVal ∧ S.env (C.program.lines g₁).right = .const cL₀) := by
                      rcases hg₁_ex_r with h1l | h1r
                      · rcases hrh with hhl | hhr
                        · exfalso; rw [h1l] at hhl; cases hhl
                        · left; rw [h1l, hhr]; exact ⟨hx_c, hh_c⟩
                      · rcases hrh with hhl | hhr
                        · right; rw [hhl, h1r]; exact ⟨hh_c, hx_c⟩
                        · exfalso; rw [h1r] at hhr; cases hhr
                    have hg₁_c_ex : ∃ cg₁ : Bool, S.env (.gate g₁) = .const cg₁ := by
                      rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · obtain ⟨c, _, hc⟩ := b2_const_both_46 _ C.program g₁ _ _ h1 h2
                        exact ⟨c, hc⟩
                      · obtain ⟨c, _, hc⟩ := b2_const_both_46 _ C.program g₁ _ _ h1 h2
                        exact ⟨c, hc⟩
                    obtain ⟨cg₁, hg₁_c⟩ := hg₁_c_ex
                    have hg₁_not_out : C.outputs 0 ≠ .gate g₁ := fun ho => by rw [ho, hg₁_c] at hout_nc; cases hout_nc
                    obtain ⟨r₁, hr₁⟩ := (hN2 g₁).resolve_left hg₁_not_out
                    have hg₁_lt_r₁ : g₁.val < r₁.val := by
                      rcases hr₁ with hl | hr
                      · have hlt := C.program.lines_left_lt r₁; rw [hl] at hlt; exact hlt
                      · have hlt := C.program.lines_right_lt r₁; rw [hr] at hlt; exact hlt
                    have hr₁_el := b2_elim_of_const_wire_46 _ C.program r₁ (.gate g₁) cg₁ hr₁ hg₁_c
                    exact four_le_card_of_mem_46 hg₀_el hh_el hg₁_el hr₁_el
                      hh_ex_ne_g₀.symm hg₁_ex_ne.symm (by omega) hh_ne_g₁ (by omega) (by omega)
                  · exact four_le_card_of_mem_46 hg₀_el hg₁_el hh_el hrh_el
                      hg₁_ex_ne.symm hh_ex_ne_g₀.symm (by omega) hh_ne_g₁.symm (Ne.symm hrh1) (by omega)
                -- **NOW IN CASE B3D (`s1.ctrlVal = !cL₀`, `s2.ctrlVal = !cR₀`, `sh.ctrlVal = !maj₀`):**
                have hs1_ctrl : s1.ctrlVal = !cL₀ := bool_eq_not_of_ne_46 hB3Bx
                have hs2_ctrl : s2.ctrlVal = !cR₀ := bool_eq_not_of_ne_46 hB3By
                have hsh_ctrl : sh.ctrlVal = !maj₀ := bool_eq_not_of_ne_46 hB3C
                -- Check `g₁, g₂, h` are NOT `C.outputs 0` (since `(x := !cL₀, y := !cR₀)` makes all 3 constant!):
                obtain ⟨hout2_nc, b2', C2', hcons2, hC2'lin, hC2'comp⟩ :=
                  b2_step_two_var_46 hU286 hxU hyU hxy (!cL₀) (!cR₀) b C hlin hcomp
                let S2 := b2SimplifyProgram (b2FixTwoInMap x (!cL₀) y (!cR₀)) C.program
                change C2'.size + S2.eliminated.card = C.size at hcons2
                have hx2_c : S2.env (.input x) = .const (!cL₀) :=
                  b2SimplifyProgramOv_env_input_const (b2FixTwoInMap x (!cL₀) y (!cR₀)) x (!cL₀)
                    (by simp [b2FixTwoInMap]) (fun _ => none) C.program
                have hy2_c : S2.env (.input y) = .const (!cR₀) :=
                  b2SimplifyProgramOv_env_input_const (b2FixTwoInMap x (!cL₀) y (!cR₀)) y (!cR₀)
                    (by simp [b2FixTwoInMap, hxy.symm]) (fun _ => none) C.program
                have hg₀_2c : S2.env (.gate g₀) = .const (!maj₀) := by
                  obtain ⟨c0, h0_eq, h0_c⟩ := b2_const_both_46
                    (b2FixTwoInMap x (!cL₀) y (!cR₀)) C.program g₀ (!cL₀) (!cR₀)
                    (by rw [hg₀_l]; exact hx2_c) (by rw [hg₀_r]; exact hy2_c)
                  have hmin_eq : (C.program.lines g₀).op (!cL₀) (!cR₀) = !maj₀ :=
                    (hmin₀ (!cL₀) (!cR₀)).mpr ⟨rfl, rfl⟩
                  rw [hmin_eq] at h0_eq; subst h0_eq; exact h0_c
                have hg₁_2c : S2.env (.gate g₁) = .const s1.majVal :=
                  (s1.sym_ctrl _ (by rw [hs1_ctrl]; exact hx2_c)).2
                have hg₂_2c : S2.env (.gate g₂) = .const s2.majVal :=
                  (s2.sym_ctrl _ (by rw [hs2_ctrl]; exact hy2_c)).2
                have hh_2c : S2.env (.gate h) = .const sh.majVal :=
                  (sh.sym_ctrl _ (by rw [hsh_ctrl]; exact hg₀_2c)).2
                have hg₁_not_out : C.outputs 0 ≠ .gate g₁ := fun ho => by rw [ho, hg₁_2c] at hout2_nc; cases hout2_nc
                have hg₂_not_out : C.outputs 0 ≠ .gate g₂ := fun ho => by rw [ho, hg₂_2c] at hout2_nc; cases hout2_nc
                have hh_not_out : C.outputs 0 ≠ .gate h := fun ho => by rw [ho, hh_2c] at hout2_nc; cases hout2_nc
                obtain ⟨u₁_ex, hu₁_ex_r⟩ := (hN2 g₁).resolve_left hg₁_not_out
                obtain ⟨u₂_ex, hu₂_ex_r⟩ := (hN2 g₂).resolve_left hg₂_not_out
                have hg₁_lt_u₁ : g₁.val < u₁_ex.val := by
                  rcases hu₁_ex_r with hl | hr
                  · have hlt := C.program.lines_left_lt u₁_ex; rw [hl] at hlt; exact hlt
                  · have hlt := C.program.lines_right_lt u₁_ex; rw [hr] at hlt; exact hlt
                have hg₂_lt_u₂ : g₂.val < u₂_ex.val := by
                  rcases hu₂_ex_r with hl | hr
                  · have hlt := C.program.lines_left_lt u₂_ex; rw [hl] at hlt; exact hlt
                  · have hlt := C.program.lines_right_lt u₂_ex; rw [hr] at hlt; exact hlt
                -- **Branch B3D-fanout-1: `fanout(g₁) ≥ 2` → `x := !cL₀` kills `{g₀, g₁, u₁_ex, u₁'}`**
                by_cases hfan1 : ∃ u₁' : Fin C.size, u₁' ≠ u₁_ex ∧
                    ((C.program.lines u₁').left = .gate g₁ ∨ (C.program.lines u₁').right = .gate g₁)
                · obtain ⟨u₁', hu₁'u, hu₁'r⟩ := hfan1
                  have hg₁_lt_u₁' : g₁.val < u₁'.val := by
                    rcases hu₁'r with hl | hr
                    · have hlt := C.program.lines_left_lt u₁'; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt u₁'; rw [hr] at hlt; exact hlt
                  apply hwin_1var x hxU (!cL₀) C.program hlin (fun z hz _ => hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x (!cL₀) C.program
                  have hg₀_el := b2_elim_of_const_wire_46 _ C.program g₀ (.input x) (!cL₀) (Or.inl hg₀_l) hx_c
                  obtain ⟨hg₁_el, hg₁_c⟩ := s1.sym_ctrl _ (by rw [hs1_ctrl]; exact hx_c)
                  have hu₁_el := b2_elim_of_const_wire_46 _ C.program u₁_ex (.gate g₁) s1.majVal hu₁_ex_r hg₁_c
                  have hu₁'_el := b2_elim_of_const_wire_46 _ C.program u₁' (.gate g₁) s1.majVal hu₁'r hg₁_c
                  exact four_le_card_of_mem_46 hg₀_el hg₁_el hu₁_el hu₁'_el
                    hg₁_ex_ne.symm (by omega) (by omega) (by omega) (by omega) hu₁'u.symm
                -- **Branch B3D-fanout-2: `fanout(g₂) ≥ 2` → `y := !cR₀` kills `{g₀, g₂, u₂_ex, u₂'}`**
                by_cases hfan2 : ∃ u₂' : Fin C.size, u₂' ≠ u₂_ex ∧
                    ((C.program.lines u₂').left = .gate g₂ ∨ (C.program.lines u₂').right = .gate g₂)
                · obtain ⟨u₂', hu₂'u, hu₂'r⟩ := hfan2
                  have hg₂_lt_u₂' : g₂.val < u₂'.val := by
                    rcases hu₂'r with hl | hr
                    · have hlt := C.program.lines_left_lt u₂'; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt u₂'; rw [hr] at hlt; exact hlt
                  apply hwin_1var y hyU (!cR₀) C.program hlin (fun z hz _ => hcomp z hz)
                  have hy_c := b2_fixOne_const_46 y (!cR₀) C.program
                  have hg₀_el := b2_elim_of_const_wire_46 _ C.program g₀ (.input y) (!cR₀) (Or.inr hg₀_r) hy_c
                  obtain ⟨hg₂_el, hg₂_c⟩ := s2.sym_ctrl _ (by rw [hs2_ctrl]; exact hy_c)
                  have hu₂_el := b2_elim_of_const_wire_46 _ C.program u₂_ex (.gate g₂) s2.majVal hu₂_ex_r hg₂_c
                  have hu₂'_el := b2_elim_of_const_wire_46 _ C.program u₂' (.gate g₂) s2.majVal hu₂'r hg₂_c
                  exact four_le_card_of_mem_46 hg₀_el hg₂_el hu₂_el hu₂'_el
                    hg₂_ex_ne.symm (by omega) (by omega) (by omega) (by omega) hu₂'u.symm
                -- Now `u₁ := u₁_ex` and `u₂ := u₂_ex` are the UNIQUE readers of `g₁` and `g₂`!
                push Not at hfan1 hfan2
                set u₁ := u₁_ex
                set u₂ := u₂_ex
                have honly_g₁ : ∀ u : Fin C.size,
                    ((C.program.lines u).left = .gate g₁ ∨ (C.program.lines u).right = .gate g₁) ↔ u = u₁ :=
                  fun u => ⟨fun hr => Classical.byContradiction fun hne => by
                    rcases hfan1 u hne with ⟨h1, h2⟩; exact hr.elim h1 h2,
                    fun heq => by rw [heq]; exact hu₁_ex_r⟩
                have honly_g₂ : ∀ u : Fin C.size,
                    ((C.program.lines u).left = .gate g₂ ∨ (C.program.lines u).right = .gate g₂) ↔ u = u₂ :=
                  fun u => ⟨fun hr => Classical.byContradiction fun hne => by
                    rcases hfan2 u hne with ⟨h1, h2⟩; exact hr.elim h1 h2,
                    fun heq => by rw [heq]; exact hu₂_ex_r⟩
                -- Pass-through specs of `g₀` on `z x = !cL₀` and `z y = !cR₀`:
                obtain ⟨neg₀_x, hneg₀_x⟩ := andType_nonctrl_left_eq_xor hmin₀
                obtain ⟨neg₀_y, hneg₀_y⟩ := andType_nonctrl_right_eq_xor hmin₀
                have hg₀_pass_x : ∀ z : Fin 521 → Bool, z x = !cL₀ → C.program.eval z g₀ = xor neg₀_x (z y) := by
                  intro z hzx; rw [C.program.eval_eq_lines z g₀, hg₀_l, hg₀_r,
                    B2Program.trace_input, B2Program.trace_input, hzx]; exact hneg₀_x _
                have hg₀_pass_y : ∀ z : Fin 521 → Bool, z y = !cR₀ → C.program.eval z g₀ = xor neg₀_y (z x) := by
                  intro z hzy; rw [C.program.eval_eq_lines z g₀, hg₀_l, hg₀_r,
                    B2Program.trace_input, B2Program.trace_input, hzy]; exact hneg₀_y _
                -- Helper for 4-gate elimination after replacing `g_c` by `const` and zeroing dead `d` on `z_in = val`:
                have hconst_and_zero_4 : ∀ (z_in : Fin 521) (hzU : z_in ∈ U) (val : Bool)
                    (g_c r_c d : Fin C.size) (c_gc : Bool),
                    g₀.val < g_c.val → g_c.val < r_c.val → d ≠ g₀ → d ≠ g_c → d ≠ r_c →
                    C.outputs 0 ≠ .gate d →
                    ((C.program.lines g₀).left = .input z_in ∨ (C.program.lines g₀).right = .input z_in) →
                    ((C.program.lines r_c).left = .gate g_c ∨ (C.program.lines r_c).right = .gate g_c) →
                    (∀ z, z z_in = val → C.program.eval z g_c = c_gc) →
                    (∀ v : Fin C.size, v ≠ g_c → (C.program.lines v).left ≠ .gate d ∧ (C.program.lines v).right ≠ .gate d) →
                    7 * (U.card - 285) + 572 ≤ 2 * s := by
                  intro z_in hzU val g_c r_c d c_gc h0gc hgcr hd0 hdgc hdrc hd_out hg₀_zin hrc_gc hgc_ev hd_only
                  obtain ⟨Q₁, hQ₁_tr, hQ₁_gc, hQ₁_ne, hQ₁_lin⟩ :=
                    b2_replace_const_on_46 (fun z => z z_in = val) C.program g_c z_in c_gc hgc_ev
                  have hd_dead : ∀ v : Fin C.size, (Q₁.lines v).left ≠ .gate d ∧ (Q₁.lines v).right ≠ .gate d := by
                    intro v
                    by_cases hv : v = g_c
                    · subst hv; rw [hQ₁_gc]; exact ⟨by simp, by simp⟩
                    · rw [hQ₁_ne v hv]; exact hd_only v hv
                  obtain ⟨Q₂, hQ₂_d, hQ₂_ne, hQ₂_lin, hQ₂_tr⟩ := b2_kill_dead_gate_in_place Q₁ d z_in hd_dead
                  apply hwin_1var z_in hzU val Q₂ (by unfold B2Circuit.linearGateCount at hlin; omega)
                    (fun z hz hzv => by rw [hQ₂_tr z (C.outputs 0) hd_out, hQ₁_tr z hzv (C.outputs 0)]; exact hcomp z hz)
                  have hzin_c := b2_fixOne_const_46 z_in val Q₂
                  have hQ₂_g₀ : Q₂.lines g₀ = C.program.lines g₀ :=
                    (hQ₂_ne g₀ hd0.symm).trans (hQ₁_ne g₀ (by omega))
                  have hQ₂_gc : Q₂.lines g_c = ⟨fun _ _ => c_gc, .input z_in, .input z_in⟩ :=
                    (hQ₂_ne g_c hdgc.symm).trans hQ₁_gc
                  have hQ₂_rc : Q₂.lines r_c = C.program.lines r_c :=
                    (hQ₂_ne r_c hdrc.symm).trans (hQ₁_ne r_c (by omega))
                  have hg₀_el := b2_elim_of_const_wire_46 _ Q₂ g₀ (.input z_in) val
                    (by rw [hQ₂_g₀]; exact hg₀_zin) hzin_c
                  obtain ⟨hgc_el, hgc_c⟩ := b2_const_ctrl_left_46 _ Q₂ g_c (.input z_in) val c_gc
                    (by rw [hQ₂_gc]) (fun _ => by rw [hQ₂_gc]) hzin_c
                  have hd_el := b2_elim_of_const_wire_46 _ Q₂ d (.input z_in) val
                    (Or.inl (by rw [hQ₂_d])) hzin_c
                  have hrc_el := b2_elim_of_const_wire_46 _ Q₂ r_c (.gate g_c) c_gc
                    (by rw [hQ₂_rc]; exact hrc_gc) hgc_c
                  exact four_le_card_of_mem_46 hg₀_el hgc_el hd_el hrc_el
                    (by omega) hd0.symm (by omega) hdgc.symm (by omega) hdrc
                -- **Branch B3D-1a: `u₁ = g₂` or `u₂ = g₁`**
                by_cases h1a1 : u₁ = g₂
                · exact hconst_and_zero_4 y hyU (!cR₀) g₂ u₂ g₁ s2.majVal
                    hg₀_lt_g₂ hg₂_lt_u₂ hg₁_ex_ne hB2 (by have := hg₁_lt_u₁; rw [h1a1] at this; omega)
                    hg₁_not_out (Or.inr hg₀_r) hu₂_ex_r
                    (fun z hzy => s2.eval_ctrl z (by rw [B2Program.trace_input, hzy, hs2_ctrl]))
                    (fun v hv => ⟨fun hl => hv (((honly_g₁ v).mp (Or.inl hl)).trans h1a1),
                                  fun hr => hv (((honly_g₁ v).mp (Or.inr hr)).trans h1a1)⟩)
                by_cases h1a2 : u₂ = g₁
                · exact hconst_and_zero_4 x hxU (!cL₀) g₁ u₁ g₂ s1.majVal
                    hg₀_lt_g₁ hg₁_lt_u₁ hg₂_ex_ne (Ne.symm hB2) (by have := hg₂_lt_u₂; rw [h1a2] at this; omega)
                    hg₂_not_out (Or.inl hg₀_l) hu₁_ex_r
                    (fun z hzx => s1.eval_ctrl z (by rw [B2Program.trace_input, hzx, hs1_ctrl]))
                    (fun v hv => ⟨fun hl => hv (((honly_g₂ v).mp (Or.inl hl)).trans h1a2),
                                  fun hr => hv (((honly_g₂ v).mp (Or.inr hr)).trans h1a2)⟩)
                -- **Branch B3D-1b-i: `readers(h) = {g₁}`**
                by_cases h1b1 : ∀ r : Fin C.size,
                    ((C.program.lines r).left = .gate h ∨ (C.program.lines r).right = .gate h) → r = g₁
                · obtain ⟨rh0, hrh0⟩ := (hN2 h).resolve_left hh_not_out
                  have hh_lt_g₁ : h.val < g₁.val := by
                    have heq := h1b1 rh0 hrh0; subst heq
                    rcases hrh0 with hl | hr
                    · have hlt := C.program.lines_left_lt rh0; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt rh0; rw [hr] at hlt; exact hlt
                  exact hconst_and_zero_4 x hxU (!cL₀) g₁ u₁ h s1.majVal
                    hg₀_lt_g₁ hg₁_lt_u₁ hh_ex_ne_g₀ hh_ne_g₁ (by omega)
                    hh_not_out (Or.inl hg₀_l) hu₁_ex_r
                    (fun z hzx => s1.eval_ctrl z (by rw [B2Program.trace_input, hzx, hs1_ctrl]))
                    (fun v hv => ⟨fun hl => hv (h1b1 v (Or.inl hl)), fun hr => hv (h1b1 v (Or.inr hr))⟩)
                -- **Branch B3D-1b-ii: `readers(h) = {g₂}`**
                by_cases h1b2 : ∀ r : Fin C.size,
                    ((C.program.lines r).left = .gate h ∨ (C.program.lines r).right = .gate h) → r = g₂
                · obtain ⟨rh0, hrh0⟩ := (hN2 h).resolve_left hh_not_out
                  have hh_lt_g₂ : h.val < g₂.val := by
                    have heq := h1b2 rh0 hrh0; subst heq
                    rcases hrh0 with hl | hr
                    · have hlt := C.program.lines_left_lt rh0; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt rh0; rw [hr] at hlt; exact hlt
                  exact hconst_and_zero_4 y hyU (!cR₀) g₂ u₂ h s2.majVal
                    hg₀_lt_g₂ hg₂_lt_u₂ hh_ex_ne_g₀ hh_ne_g₂ (by omega)
                    hh_not_out (Or.inr hg₀_r) hu₂_ex_r
                    (fun z hzy => s2.eval_ctrl z (by rw [B2Program.trace_input, hzy, hs2_ctrl]))
                    (fun v hv => ⟨fun hl => hv (h1b2 v (Or.inl hl)), fun hr => hv (h1b2 v (Or.inr hr))⟩)
                -- **Branch B3D-1b-iii: `readers(h) = {g₁, g₂}`**
                by_cases h1b3 : ((C.program.lines g₁).left = .gate h ∨ (C.program.lines g₁).right = .gate h) ∧
                    ((C.program.lines g₂).left = .gate h ∨ (C.program.lines g₂).right = .gate h) ∧
                    ∀ r : Fin C.size, ((C.program.lines r).left = .gate h ∨ (C.program.lines r).right = .gate h) →
                      (r = g₁ ∨ r = g₂)
                · rcases h1b3 with ⟨hg₁_rh, hg₂_rh, hall_rh⟩
                  have hh_lt_g₁ : h.val < g₁.val := by
                    rcases hg₁_rh with hl | hr
                    · have hlt := C.program.lines_left_lt g₁; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt g₁; rw [hr] at hlt; exact hlt
                  have hh_lt_g₂ : h.val < g₂.val := by
                    rcases hg₂_rh with hl | hr
                    · have hlt := C.program.lines_left_lt g₂; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt g₂; rw [hr] at hlt; exact hlt
                  let w_h := otherWire46 (C.program.lines h) (.gate g₀)
                  have hwh_lt_g₂ : b2WireLt w_h g₂ := by
                    have hlt := sh.other_lt
                    cases hw : w_h with
                    | input _ => trivial
                    | gate w => dsimp only [w_h] at hw; rw [hw] at hlt; exact lt_trans hlt hh_lt_g₂
                  have hwo_g₂ : otherWire46 (C.program.lines g₂) (.input y) = .gate h := by
                    rcases (s2.ports_iff (.gate h)).mp hg₂_rh with heq | heq
                    · cases heq
                    · exact heq.symm
                  -- Step 1: on `z x = !cL₀`, replace `g₂` by `⟨op₂', .input y, w_h⟩`!
                  obtain ⟨Q₁, op₂', _, hQ₁_tr, hQ₁_g₂, hQ₁_ne, hQ₁_lin⟩ :=
                    b2_replace_shared_and_on_46 (fun z => z x = !cL₀) C.program g₂ (.input y) w_h
                      trivial hwh_lt_g₂ s2.ordOp sh.ordOp s2.ordOp_and sh.ordOp_and false false neg₀_x
                      (fun z hzx => by
                        rw [s2.eval_ord z, hwo_g₂, B2Program.trace_gate, sh.eval_ord z,
                          B2Program.trace_gate, hg₀_pass_x z hzx, B2Program.trace_input]
                        simp only [Bool.false_xor]; rfl)
                  -- Step 2: on `z x = !cL₀`, replace `g₁` by `const s1.majVal`!
                  obtain ⟨Q₂, hQ₂_tr, hQ₂_g₁, hQ₂_ne, hQ₂_lin⟩ :=
                    b2_replace_const_on_46 (fun z => z x = !cL₀) Q₁ g₁ x s1.majVal
                      (fun z hzx => by
                        have h := hQ₁_tr z hzx (.gate g₁)
                        simpa using h.trans (s1.eval_ctrl z (by rw [B2Program.trace_input, hzx, hs1_ctrl])))
                  -- Step 3: `h` now has ZERO readers in `Q₂`, so zero `h` in-place with `.input x`!
                  have hh_dead : ∀ v : Fin C.size, (Q₂.lines v).left ≠ .gate h ∧ (Q₂.lines v).right ≠ .gate h := by
                    intro v
                    by_cases hv1 : v = g₁
                    · subst hv1; rw [hQ₂_g₁]; exact ⟨by simp, by simp⟩
                    · rw [hQ₂_ne v hv1]
                      by_cases hv2 : v = g₂
                      · subst hv2; rw [hQ₁_g₂]
                        refine ⟨by simp, fun hEq => ?_⟩
                        have hlt := sh.other_lt; dsimp only [w_h] at hEq; rw [hEq] at hlt; exact lt_irrefl _ hlt
                      · rw [hQ₁_ne v hv2]
                        exact ⟨fun hl => (hall_rh v (Or.inl hl)).elim hv1 hv2,
                               fun hr => (hall_rh v (Or.inr hr)).elim hv1 hv2⟩
                  obtain ⟨Q₃, hQ₃_h, hQ₃_ne, hQ₃_lin, hQ₃_tr⟩ := b2_kill_dead_gate_in_place Q₂ h x hh_dead
                  apply hwin_1var x hxU (!cL₀) Q₃ (by unfold B2Circuit.linearGateCount at hlin; omega)
                    (fun z hz hzx => by
                      rw [hQ₃_tr z (C.outputs 0) hh_not_out, hQ₂_tr z hzx (C.outputs 0), hQ₁_tr z hzx (C.outputs 0)]
                      exact hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x (!cL₀) Q₃
                  have hQ₃_g₀ : Q₃.lines g₀ = C.program.lines g₀ :=
                    (hQ₃_ne g₀ hh_ex_ne_g₀.symm).trans ((hQ₂_ne g₀ hg₁_ex_ne.symm).trans (hQ₁_ne g₀ hg₂_ex_ne.symm))
                  have hQ₃_g₁ : Q₃.lines g₁ = ⟨fun _ _ => s1.majVal, .input x, .input x⟩ :=
                    (hQ₃_ne g₁ hh_ne_g₁.symm).trans hQ₂_g₁
                  have hQ₃_u₁ : Q₃.lines u₁ = C.program.lines u₁ :=
                    (hQ₃_ne u₁ (by omega)).trans ((hQ₂_ne u₁ (by omega)).trans (hQ₁_ne u₁ h1a1))
                  have hg₀_el := b2_elim_of_const_wire_46 _ Q₃ g₀ (.input x) (!cL₀)
                    (Or.inl (by rw [hQ₃_g₀]; exact hg₀_l)) hx_c
                  obtain ⟨hg₁_el, hg₁_c⟩ := b2_const_ctrl_left_46 _ Q₃ g₁ (.input x) (!cL₀) s1.majVal
                    (by rw [hQ₃_g₁]) (fun _ => by rw [hQ₃_g₁]) hx_c
                  have hh_el := b2_elim_of_const_wire_46 _ Q₃ h (.input x) (!cL₀)
                    (Or.inl (by rw [hQ₃_h])) hx_c
                  have hu₁_el := b2_elim_of_const_wire_46 _ Q₃ u₁ (.gate g₁) s1.majVal
                    (by rw [hQ₃_u₁]; exact hu₁_ex_r) hg₁_c
                  exact four_le_card_of_mem_46 hg₀_el hg₁_el hh_el hu₁_el
                    hg₁_ex_ne.symm hh_ex_ne_g₀.symm (by omega) hh_ne_g₁.symm (by omega) (by omega)
                -- **Branch B3D-1c: `u₁ = h` or `u₂ = h`**
                by_cases h1c1 : u₁ = h
                · have hg₁_lt_h : g₁.val < h.val := by rw [← h1c1]; exact hg₁_lt_u₁
                  let w₁ := otherWire46 (C.program.lines g₁) (.input x)
                  have hw₁_lt_h : b2WireLt w₁ h := by
                    have hlt := s1.other_lt
                    cases hw : w₁ with
                    | input _ => trivial
                    | gate w => dsimp only [w₁] at hw; rw [hw] at hlt; exact lt_trans hlt hg₁_lt_h
                  have hwo_h : otherWire46 (C.program.lines h) (.gate g₀) = .gate g₁ := by
                    have hhr : (C.program.lines h).left = .gate g₁ ∨ (C.program.lines h).right = .gate g₁ := by
                      rw [← h1c1]; exact hu₁_ex_r
                    rcases (sh.ports_iff (.gate g₁)).mp hhr with heq | heq
                    · exact absurd (B2Wire.gate.inj heq) hg₁_ex_ne
                    · exact heq.symm
                  -- Note `u₂ ≠ h` (since `h`'s two ports are `.gate g₀` and `.gate g₁`, neither of which is `.gate g₂`!)
                  have hu₂_ne_h : u₂ ≠ h := fun heq => by
                    have hhr : (C.program.lines h).left = .gate g₂ ∨ (C.program.lines h).right = .gate g₂ := by
                      rw [← heq]; exact hu₂_ex_r
                    rcases (sh.ports_iff (.gate g₂)).mp hhr with h0 | h1
                    · exact hg₂_ex_ne (B2Wire.gate.inj h0)
                    · rw [hwo_h] at h1; exact hB2 (B2Wire.gate.inj h1).symm
                  obtain ⟨Q₁, oph', _, hQ₁_tr, hQ₁_h, hQ₁_ne, hQ₁_lin⟩ :=
                    b2_replace_shared_and_on_46 (fun z => z y = !cR₀) C.program h (.input x) w₁
                      trivial hw₁_lt_h sh.ordOp s1.ordOp sh.ordOp_and s1.ordOp_and neg₀_y false false
                      (fun z hzy => by
                        rw [sh.eval_ord z, hwo_h, B2Program.trace_gate, B2Program.trace_gate,
                          hg₀_pass_y z hzy, s1.eval_ord z, B2Program.trace_input]
                        simp only [Bool.false_xor]; rfl)
                  have hg₁_dead : ∀ v : Fin C.size, (Q₁.lines v).left ≠ .gate g₁ ∧ (Q₁.lines v).right ≠ .gate g₁ := by
                    intro v
                    by_cases hvh : v = h
                    · subst hvh; rw [hQ₁_h]
                      refine ⟨by simp, fun hEq => ?_⟩
                      have hlt := s1.other_lt; dsimp only [w₁] at hEq; rw [hEq] at hlt; exact lt_irrefl _ hlt
                    · rw [hQ₁_ne v hvh]
                      exact ⟨fun hl => hvh (((honly_g₁ v).mp (Or.inl hl)).trans h1c1),
                             fun hr => hvh (((honly_g₁ v).mp (Or.inr hr)).trans h1c1)⟩
                  obtain ⟨Q₂, hQ₂_g₁, hQ₂_ne, hQ₂_lin, hQ₂_tr⟩ := b2_kill_dead_gate_in_place Q₁ g₁ y hg₁_dead
                  apply hwin_1var y hyU (!cR₀) Q₂ (by unfold B2Circuit.linearGateCount at hlin; omega)
                    (fun z hz hzy => by
                      rw [hQ₂_tr z (C.outputs 0) hg₁_not_out, hQ₁_tr z hzy (C.outputs 0)]
                      exact hcomp z hz)
                  have hy_c := b2_fixOne_const_46 y (!cR₀) Q₂
                  have hQ₂_g₀ : Q₂.lines g₀ = C.program.lines g₀ :=
                    (hQ₂_ne g₀ hg₁_ex_ne.symm).trans (hQ₁_ne g₀ hh_ex_ne_g₀.symm)
                  have hQ₂_g₂ : Q₂.lines g₂ = C.program.lines g₂ :=
                    (hQ₂_ne g₂ (Ne.symm hB2)).trans (hQ₁_ne g₂ hh_ne_g₂.symm)
                  have hQ₂_u₂ : Q₂.lines u₂ = C.program.lines u₂ :=
                    (hQ₂_ne u₂ h1a2).trans (hQ₁_ne u₂ hu₂_ne_h)
                  have hg₀_el := b2_elim_of_const_wire_46 _ Q₂ g₀ (.input y) (!cR₀)
                    (Or.inr (by rw [hQ₂_g₀]; exact hg₀_r)) hy_c
                  have hg₁_el := b2_elim_of_const_wire_46 _ Q₂ g₁ (.input y) (!cR₀)
                    (Or.inl (by rw [hQ₂_g₁])) hy_c
                  obtain ⟨hg₂_el, hg₂_c⟩ := s2.sym_ctrl_of_eq Q₂ hQ₂_g₂ _ (by rw [hs2_ctrl]; exact hy_c)
                  have hu₂_el := b2_elim_of_const_wire_46 _ Q₂ u₂ (.gate g₂) s2.majVal
                    (by rw [hQ₂_u₂]; exact hu₂_ex_r) hg₂_c
                  exact four_le_card_of_mem_46 hg₀_el hg₁_el hg₂_el hu₂_el
                    hg₁_ex_ne.symm hg₂_ex_ne.symm (by omega) hB2 (Ne.symm h1a2) (by omega)
                by_cases h1c2 : u₂ = h
                · have hg₂_lt_h : g₂.val < h.val := by rw [← h1c2]; exact hg₂_lt_u₂
                  let w₂ := otherWire46 (C.program.lines g₂) (.input y)
                  have hw₂_lt_h : b2WireLt w₂ h := by
                    have hlt := s2.other_lt
                    cases hw : w₂ with
                    | input _ => trivial
                    | gate w => dsimp only [w₂] at hw; rw [hw] at hlt; exact lt_trans hlt hg₂_lt_h
                  have hwo_h : otherWire46 (C.program.lines h) (.gate g₀) = .gate g₂ := by
                    have hhr : (C.program.lines h).left = .gate g₂ ∨ (C.program.lines h).right = .gate g₂ := by
                      rw [← h1c2]; exact hu₂_ex_r
                    rcases (sh.ports_iff (.gate g₂)).mp hhr with heq | heq
                    · exact absurd (B2Wire.gate.inj heq) hg₂_ex_ne
                    · exact heq.symm
                  obtain ⟨Q₁, oph', _, hQ₁_tr, hQ₁_h, hQ₁_ne, hQ₁_lin⟩ :=
                    b2_replace_shared_and_on_46 (fun z => z x = !cL₀) C.program h (.input y) w₂
                      trivial hw₂_lt_h sh.ordOp s2.ordOp sh.ordOp_and s2.ordOp_and neg₀_x false false
                      (fun z hzx => by
                        rw [sh.eval_ord z, hwo_h, B2Program.trace_gate, B2Program.trace_gate,
                          hg₀_pass_x z hzx, s2.eval_ord z, B2Program.trace_input]
                        simp only [Bool.false_xor]; rfl)
                  have hg₂_dead : ∀ v : Fin C.size, (Q₁.lines v).left ≠ .gate g₂ ∧ (Q₁.lines v).right ≠ .gate g₂ := by
                    intro v
                    by_cases hvh : v = h
                    · subst hvh; rw [hQ₁_h]
                      refine ⟨by simp, fun hEq => ?_⟩
                      have hlt := s2.other_lt; dsimp only [w₂] at hEq; rw [hEq] at hlt; exact lt_irrefl _ hlt
                    · rw [hQ₁_ne v hvh]
                      exact ⟨fun hl => hvh (((honly_g₂ v).mp (Or.inl hl)).trans h1c2),
                             fun hr => hvh (((honly_g₂ v).mp (Or.inr hr)).trans h1c2)⟩
                  obtain ⟨Q₂, hQ₂_g₂, hQ₂_ne, hQ₂_lin, hQ₂_tr⟩ := b2_kill_dead_gate_in_place Q₁ g₂ x hg₂_dead
                  apply hwin_1var x hxU (!cL₀) Q₂ (by unfold B2Circuit.linearGateCount at hlin; omega)
                    (fun z hz hzx => by
                      rw [hQ₂_tr z (C.outputs 0) hg₂_not_out, hQ₁_tr z hzx (C.outputs 0)]
                      exact hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x (!cL₀) Q₂
                  have hQ₂_g₀ : Q₂.lines g₀ = C.program.lines g₀ :=
                    (hQ₂_ne g₀ hg₂_ex_ne.symm).trans (hQ₁_ne g₀ hh_ex_ne_g₀.symm)
                  have hQ₂_g₁ : Q₂.lines g₁ = C.program.lines g₁ :=
                    (hQ₂_ne g₁ hB2).trans (hQ₁_ne g₁ hh_ne_g₁.symm)
                  have hQ₂_u₁ : Q₂.lines u₁ = C.program.lines u₁ :=
                    (hQ₂_ne u₁ h1a1).trans (hQ₁_ne u₁ h1c1)
                  have hg₀_el := b2_elim_of_const_wire_46 _ Q₂ g₀ (.input x) (!cL₀)
                    (Or.inl (by rw [hQ₂_g₀]; exact hg₀_l)) hx_c
                  have hg₂_el := b2_elim_of_const_wire_46 _ Q₂ g₂ (.input x) (!cL₀)
                    (Or.inl (by rw [hQ₂_g₂])) hx_c
                  obtain ⟨hg₁_el, hg₁_c⟩ := s1.sym_ctrl_of_eq Q₂ hQ₂_g₁ _ (by rw [hs1_ctrl]; exact hx_c)
                  have hu₁_el := b2_elim_of_const_wire_46 _ Q₂ u₁ (.gate g₁) s1.majVal
                    (by rw [hQ₂_u₁]; exact hu₁_ex_r) hg₁_c
                  exact four_le_card_of_mem_46 hg₀_el hg₂_el hg₁_el hu₁_el
                    hg₂_ex_ne.symm hg₁_ex_ne.symm (by omega) (Ne.symm hB2) (Ne.symm h1a1) (by omega)
                -- **Branch B3D-cascade: `s1.majVal` controls `g₁` in `u₁` OR `s2.majVal` controls `g₂` in `u₂`!**
                obtain ⟨su₁⟩ := b2_andGate_port_spec_46 C.program u₁ (.gate g₁) (hN1 u₁).1 (hallAnd u₁) hu₁_ex_r
                obtain ⟨su₂⟩ := b2_andGate_port_spec_46 C.program u₂ (.gate g₂) (hN1 u₂).1 (hallAnd u₂) hu₂_ex_r
                by_cases hcasc1 : su₁.ctrlVal = s1.majVal
                · apply hwin_1var x hxU (!cL₀) C.program hlin (fun z hz _ => hcomp z hz)
                  obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hxU (!cL₀) b C.program (C.outputs 0) hlin
                    (fun z hz _ => hcomp z hz)
                  have hx_c := b2_fixOne_const_46 x (!cL₀) C.program
                  have hg₀_el := b2_elim_of_const_wire_46 _ C.program g₀ (.input x) (!cL₀) (Or.inl hg₀_l) hx_c
                  obtain ⟨hg₁_el, hg₁_c⟩ := s1.sym_ctrl _ (by rw [hs1_ctrl]; exact hx_c)
                  obtain ⟨hu₁_el, hu₁_c⟩ := su₁.sym_ctrl _ (by rw [hcasc1]; exact hg₁_c)
                  have hu₁_not_out : C.outputs 0 ≠ .gate u₁ := fun ho => by rw [ho, hu₁_c] at hout_nc; cases hout_nc
                  obtain ⟨ru₁, hru₁⟩ := (hN2 u₁).resolve_left hu₁_not_out
                  have hu₁_lt_ru₁ : u₁.val < ru₁.val := by
                    rcases hru₁ with hl | hr
                    · have hlt := C.program.lines_left_lt ru₁; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt ru₁; rw [hr] at hlt; exact hlt
                  have hru₁_el := b2_elim_of_const_wire_46 _ C.program ru₁ (.gate u₁) su₁.majVal hru₁ hu₁_c
                  exact four_le_card_of_mem_46 hg₀_el hg₁_el hu₁_el hru₁_el
                    hg₁_ex_ne.symm (by omega) (by omega) (by omega) (by omega) (by omega)
                by_cases hcasc2 : su₂.ctrlVal = s2.majVal
                · apply hwin_1var y hyU (!cR₀) C.program hlin (fun z hz _ => hcomp z hz)
                  obtain ⟨hout_nc, _⟩ := b2_step_one_var_46 hU hyU (!cR₀) b C.program (C.outputs 0) hlin
                    (fun z hz _ => hcomp z hz)
                  have hy_c := b2_fixOne_const_46 y (!cR₀) C.program
                  have hg₀_el := b2_elim_of_const_wire_46 _ C.program g₀ (.input y) (!cR₀) (Or.inr hg₀_r) hy_c
                  obtain ⟨hg₂_el, hg₂_c⟩ := s2.sym_ctrl _ (by rw [hs2_ctrl]; exact hy_c)
                  obtain ⟨hu₂_el, hu₂_c⟩ := su₂.sym_ctrl _ (by rw [hcasc2]; exact hg₂_c)
                  have hu₂_not_out : C.outputs 0 ≠ .gate u₂ := fun ho => by rw [ho, hu₂_c] at hout_nc; cases hout_nc
                  obtain ⟨ru₂, hru₂⟩ := (hN2 u₂).resolve_left hu₂_not_out
                  have hu₂_lt_ru₂ : u₂.val < ru₂.val := by
                    rcases hru₂ with hl | hr
                    · have hlt := C.program.lines_left_lt ru₂; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt ru₂; rw [hr] at hlt; exact hlt
                  have hru₂_el := b2_elim_of_const_wire_46 _ C.program ru₂ (.gate u₂) su₂.majVal hru₂ hu₂_c
                  exact four_le_card_of_mem_46 hg₀_el hg₂_el hu₂_el hru₂_el
                    hg₂_ex_ne.symm (by omega) (by omega) (by omega) (by omega) (by omega)
                -- Now `s1.majVal = !su₁.ctrlVal` and `s2.majVal = !su₂.ctrlVal`!
                have hs1_nc : s1.majVal = !su₁.ctrlVal := bool_eq_not_of_ne_46 (Ne.symm hcasc1)
                have hs2_nc : s2.majVal = !su₂.ctrlVal := bool_eq_not_of_ne_46 (Ne.symm hcasc2)
                -- Helper for `G6` / `G6'` / `G6''`: after replacing `t` on `z z_in = val` so `d₁` becomes dead
                -- and zeroing `d₁` makes `d₂` dead, zeroing BOTH `d₁, d₂` with `.input z_in` kills `{g₀, g_keep, d₁, d₂}`!
                have hdouble_zero_4 : ∀ (z_in : Fin 521) (hzU : z_in ∈ U) (val : Bool)
                    (g_keep d₁ d₂ : Fin C.size) (Q₁ : B2Program 521 C.size),
                    g₀ ≠ g_keep → g₀ ≠ d₁ → g₀ ≠ d₂ → g_keep ≠ d₁ → g_keep ≠ d₂ → d₁ ≠ d₂ →
                    C.outputs 0 ≠ .gate d₁ → C.outputs 0 ≠ .gate d₂ →
                    Q₁.linearGateCount ≤ C.program.linearGateCount →
                    (∀ z, z z_in = val → ∀ w, Q₁.trace z w = C.program.trace z w) →
                    ((Q₁.lines g₀).left = .input z_in ∨ (Q₁.lines g₀).right = .input z_in) →
                    ((Q₁.lines g_keep).left = .input z_in ∨ (Q₁.lines g_keep).right = .input z_in) →
                    (∀ v : Fin C.size, (Q₁.lines v).left ≠ .gate d₁ ∧ (Q₁.lines v).right ≠ .gate d₁) →
                    (∀ v : Fin C.size, v ≠ d₁ → (Q₁.lines v).left ≠ .gate d₂ ∧ (Q₁.lines v).right ≠ .gate d₂) →
                    7 * (U.card - 285) + 572 ≤ 2 * s := by
                  intro z_in hzU val g_keep d₁ d₂ Q₁ h0k h01 h02 hk1 hk2 h12 hout1 hout2 hQ₁lin hQ₁tr hg₀z hgkz hd₁_dead hd₂_only
                  obtain ⟨Q₂, hQ₂_d₁, hQ₂_ne, hQ₂_lin, hQ₂_tr⟩ := b2_kill_dead_gate_in_place Q₁ d₁ z_in hd₁_dead
                  have hd₂_dead : ∀ v : Fin C.size, (Q₂.lines v).left ≠ .gate d₂ ∧ (Q₂.lines v).right ≠ .gate d₂ := by
                    intro v
                    by_cases hv1 : v = d₁
                    · subst hv1; rw [hQ₂_d₁]; exact ⟨by simp, by simp⟩
                    · rw [hQ₂_ne v hv1]; exact hd₂_only v hv1
                  obtain ⟨Q₃, hQ₃_d₂, hQ₃_ne, hQ₃_lin, hQ₃_tr⟩ := b2_kill_dead_gate_in_place Q₂ d₂ z_in hd₂_dead
                  apply hwin_1var z_in hzU val Q₃ (by unfold B2Circuit.linearGateCount at hlin; omega)
                    (fun z hz hzv => by
                      rw [hQ₃_tr z (C.outputs 0) hout2, hQ₂_tr z (C.outputs 0) hout1, hQ₁tr z hzv (C.outputs 0)]
                      exact hcomp z hz)
                  have hzin_c := b2_fixOne_const_46 z_in val Q₃
                  have hQ₃_g₀ : Q₃.lines g₀ = Q₁.lines g₀ := (hQ₃_ne g₀ h02).trans (hQ₂_ne g₀ h01)
                  have hQ₃_gk : Q₃.lines g_keep = Q₁.lines g_keep := (hQ₃_ne g_keep hk2).trans (hQ₂_ne g_keep hk1)
                  have hQ₃_d₁ : Q₃.lines d₁ = ⟨fun _ _ => false, .input z_in, .input z_in⟩ :=
                    (hQ₃_ne d₁ h12).trans hQ₂_d₁
                  have hg₀_el := b2_elim_of_const_wire_46 _ Q₃ g₀ (.input z_in) val
                    (by rw [hQ₃_g₀]; exact hg₀z) hzin_c
                  have hgk_el := b2_elim_of_const_wire_46 _ Q₃ g_keep (.input z_in) val
                    (by rw [hQ₃_gk]; exact hgkz) hzin_c
                  have hd₁_el := b2_elim_of_const_wire_46 _ Q₃ d₁ (.input z_in) val
                    (Or.inl (by rw [hQ₃_d₁])) hzin_c
                  have hd₂_el := b2_elim_of_const_wire_46 _ Q₃ d₂ (.input z_in) val
                    (Or.inl (by rw [hQ₃_d₂])) hzin_c
                  exact four_le_card_of_mem_46 hg₀_el hgk_el hd₁_el hd₂_el h0k h01 h02 hk1 hk2 h12
                -- **Branch B3D-G6: `u₁ = u₂` and `readers(u₁) = {h}`**
                by_cases hG6 : u₁ = u₂ ∧ ∀ r : Fin C.size,
                    ((C.program.lines r).left = .gate u₁ ∨ (C.program.lines r).right = .gate u₁) → r = h
                · rcases hG6 with ⟨hu12, hall_rv⟩
                  have hu₁_not_out : C.outputs 0 ≠ .gate u₁ := by
                    intro ho
                    have hboth : (S2.env (C.program.lines u₁).left = .const s1.majVal ∧
                        S2.env (C.program.lines u₁).right = .const s2.majVal) ∨
                        (S2.env (C.program.lines u₁).left = .const s2.majVal ∧
                        S2.env (C.program.lines u₁).right = .const s1.majVal) := by
                      have hr2 : (C.program.lines u₁).left = .gate g₂ ∨ (C.program.lines u₁).right = .gate g₂ := by
                        rw [hu12]; exact hu₂_ex_r
                      rcases hu₁_ex_r with h1l | h1r
                      · rcases hr2 with h2l | h2r
                        · exfalso; rw [h1l] at h2l; exact hB2 (B2Wire.gate.inj h2l)
                        · left; rw [h1l, h2r]; exact ⟨hg₁_2c, hg₂_2c⟩
                      · rcases hr2 with h2l | h2r
                        · right; rw [h2l, h1r]; exact ⟨hg₂_2c, hg₁_2c⟩
                        · exfalso; rw [h1r] at h2r; exact hB2 (B2Wire.gate.inj h2r)
                    rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · obtain ⟨cu, _, hcu⟩ := b2_const_both_46 _ C.program u₁ _ _ h1 h2
                      rw [ho, hcu] at hout2_nc; cases hout2_nc
                    · obtain ⟨cu, _, hcu⟩ := b2_const_both_46 _ C.program u₁ _ _ h1 h2
                      rw [ho, hcu] at hout2_nc; cases hout2_nc
                  obtain ⟨rv0, hrv0⟩ := (hN2 u₁).resolve_left hu₁_not_out
                  have hh_reads_u₁ : (C.program.lines h).left = .gate u₁ ∨ (C.program.lines h).right = .gate u₁ := by
                    have heq := hall_rv rv0 hrv0; subst heq; exact hrv0
                  have hu₁_lt_h : u₁.val < h.val := by
                    rcases hh_reads_u₁ with hl | hr
                    · have hlt := C.program.lines_left_lt h; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt h; rw [hr] at hlt; exact hlt
                  have hg₂_lt_u₁ : g₂.val < u₁.val := by rw [hu12]; exact hg₂_lt_u₂
                  let w₂ := otherWire46 (C.program.lines g₂) (.input y)
                  have hw₂_lt_h : b2WireLt w₂ h := by
                    have hlt := s2.other_lt
                    cases hw : w₂ with
                    | input _ => trivial
                    | gate w => dsimp only [w₂] at hw; rw [hw] at hlt; exact lt_trans hlt (lt_trans hg₂_lt_u₁ hu₁_lt_h)
                  have hwo_u₁ : otherWire46 (C.program.lines u₁) (.gate g₁) = .gate g₂ := by
                    have hr2 : (C.program.lines u₁).left = .gate g₂ ∨ (C.program.lines u₁).right = .gate g₂ := by
                      rw [hu12]; exact hu₂_ex_r
                    rcases (su₁.ports_iff (.gate g₂)).mp hr2 with heq | heq
                    · exact absurd (B2Wire.gate.inj heq) (Ne.symm hB2)
                    · exact heq.symm
                  have hwo_h : otherWire46 (C.program.lines h) (.gate g₀) = .gate u₁ := by
                    rcases (sh.ports_iff (.gate u₁)).mp hh_reads_u₁ with heq | heq
                    · have := B2Wire.gate.inj heq; omega
                    · exact heq.symm
                  obtain ⟨Q₁, oph', _, hQ₁_tr, hQ₁_h, hQ₁_ne, hQ₁_lin⟩ :=
                    b2_replace_shared_and_on_46 (fun z => z x = !cL₀) C.program h (.input y) w₂
                      trivial hw₂_lt_h sh.ordOp s2.ordOp sh.ordOp_and s2.ordOp_and neg₀_x su₁.passNeg false
                      (fun z hzx => by
                        have hg₁_ev : C.program.eval z g₁ = !su₁.ctrlVal := by
                          rw [← hs1_nc]; exact s1.eval_ctrl z (by rw [B2Program.trace_input, hzx, hs1_ctrl])
                        have hu₁_ev : C.program.eval z u₁ = xor su₁.passNeg (C.program.eval z g₂) := by
                          have hp := su₁.eval_pass z (by rw [B2Program.trace_gate]; exact hg₁_ev)
                          rwa [hwo_u₁, B2Program.trace_gate] at hp
                        rw [sh.eval_ord z, hwo_h, B2Program.trace_gate, B2Program.trace_gate,
                          hg₀_pass_x z hzx, hu₁_ev, s2.eval_ord z, B2Program.trace_input]
                        simp only [Bool.false_xor]; rfl)
                  exact hdouble_zero_4 x hxU (!cL₀) g₁ u₁ g₂ Q₁
                    hg₁_ex_ne.symm (by omega) hg₂_ex_ne.symm (by omega) hB2 (by omega)
                    hu₁_not_out hg₂_not_out hQ₁_lin hQ₁_tr
                    (Or.inl (by rw [hQ₁_ne g₀ hh_ex_ne_g₀.symm]; exact hg₀_l))
                    (by rw [hQ₁_ne g₁ hh_ne_g₁.symm]; exact hg₁_ex_r)
                    (fun v => by
                      by_cases hvh : v = h
                      · subst hvh; rw [hQ₁_h]; refine ⟨by simp, fun hEq => ?_⟩
                        have hlt := s2.other_lt; dsimp only [w₂] at hEq; rw [hEq] at hlt
                        change u₁.val < g₂.val at hlt; omega
                      · rw [hQ₁_ne v hvh]
                        exact ⟨fun hl => hvh (hall_rv v (Or.inl hl)), fun hr => hvh (hall_rv v (Or.inr hr))⟩)
                    (fun v hv1 => by
                      by_cases hvh : v = h
                      · subst hvh; rw [hQ₁_h]; refine ⟨by simp, fun hEq => ?_⟩
                        have hlt := s2.other_lt; dsimp only [w₂] at hEq; rw [hEq] at hlt; exact lt_irrefl _ hlt
                      · rw [hQ₁_ne v hvh]
                        exact ⟨fun hl => hv1 (((honly_g₂ v).mp (Or.inl hl)).trans hu12.symm),
                               fun hr => hv1 (((honly_g₂ v).mp (Or.inr hr)).trans hu12.symm)⟩)
                -- **Branch B3D-G6': `readers(h) = {u₁}` and `readers(u₁) = {g₂}`**
                by_cases hG6p1 : (∀ r : Fin C.size,
                    ((C.program.lines r).left = .gate h ∨ (C.program.lines r).right = .gate h) → r = u₁) ∧
                    (∀ r : Fin C.size,
                    ((C.program.lines r).left = .gate u₁ ∨ (C.program.lines r).right = .gate u₁) → r = g₂)
                · rcases hG6p1 with ⟨hall_rh, hall_ru₁⟩
                  obtain ⟨rh0, hrh0⟩ := (hN2 h).resolve_left hh_not_out
                  have hu₁_reads_h : (C.program.lines u₁).left = .gate h ∨ (C.program.lines u₁).right = .gate h := by
                    have heq := hall_rh rh0 hrh0; subst heq; exact hrh0
                  have hh_lt_u₁ : h.val < u₁.val := by
                    rcases hu₁_reads_h with hl | hr
                    · have hlt := C.program.lines_left_lt u₁; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt u₁; rw [hr] at hlt; exact hlt
                  have hu₁_not_out : C.outputs 0 ≠ .gate u₁ := by
                    intro ho
                    have hboth : (S2.env (C.program.lines u₁).left = .const s1.majVal ∧
                        S2.env (C.program.lines u₁).right = .const sh.majVal) ∨
                        (S2.env (C.program.lines u₁).left = .const sh.majVal ∧
                        S2.env (C.program.lines u₁).right = .const s1.majVal) := by
                      rcases hu₁_ex_r with h1l | h1r
                      · rcases hu₁_reads_h with hhl | hhr
                        · exfalso; rw [h1l] at hhl; exact hh_ne_g₁ (B2Wire.gate.inj hhl).symm
                        · left; rw [h1l, hhr]; exact ⟨hg₁_2c, hh_2c⟩
                      · rcases hu₁_reads_h with hhl | hhr
                        · right; rw [hhl, h1r]; exact ⟨hh_2c, hg₁_2c⟩
                        · exfalso; rw [h1r] at hhr; exact hh_ne_g₁ (B2Wire.gate.inj hhr).symm
                    rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · obtain ⟨cu, _, hcu⟩ := b2_const_both_46 _ C.program u₁ _ _ h1 h2
                      rw [ho, hcu] at hout2_nc; cases hout2_nc
                    · obtain ⟨cu, _, hcu⟩ := b2_const_both_46 _ C.program u₁ _ _ h1 h2
                      rw [ho, hcu] at hout2_nc; cases hout2_nc
                  obtain ⟨rv0, hrv0⟩ := (hN2 u₁).resolve_left hu₁_not_out
                  have hg₂_reads_u₁ : (C.program.lines g₂).left = .gate u₁ ∨ (C.program.lines g₂).right = .gate u₁ := by
                    have heq := hall_ru₁ rv0 hrv0; subst heq; exact hrv0
                  have hu₁_lt_g₂ : u₁.val < g₂.val := by
                    rcases hg₂_reads_u₁ with hl | hr
                    · have hlt := C.program.lines_left_lt g₂; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt g₂; rw [hr] at hlt; exact hlt
                  let w_h := otherWire46 (C.program.lines h) (.gate g₀)
                  have hwh_lt_g₂ : b2WireLt w_h g₂ := by
                    have hlt := sh.other_lt
                    cases hw : w_h with
                    | input _ => trivial
                    | gate w => dsimp only [w_h] at hw; rw [hw] at hlt; exact lt_trans hlt (lt_trans hh_lt_u₁ hu₁_lt_g₂)
                  have hwo_u₁ : otherWire46 (C.program.lines u₁) (.gate g₁) = .gate h := by
                    rcases (su₁.ports_iff (.gate h)).mp hu₁_reads_h with heq | heq
                    · exact absurd (B2Wire.gate.inj heq) hh_ne_g₁
                    · exact heq.symm
                  have hwo_g₂ : otherWire46 (C.program.lines g₂) (.input y) = .gate u₁ := by
                    rcases (s2.ports_iff (.gate u₁)).mp hg₂_reads_u₁ with heq | heq
                    · cases heq
                    · exact heq.symm
                  obtain ⟨Q₁, op₂', _, hQ₁_tr, hQ₁_g₂, hQ₁_ne, hQ₁_lin⟩ :=
                    b2_replace_shared_and_on_46 (fun z => z x = !cL₀) C.program g₂ (.input y) w_h
                      trivial hwh_lt_g₂ s2.ordOp sh.ordOp s2.ordOp_and sh.ordOp_and false su₁.passNeg neg₀_x
                      (fun z hzx => by
                        have hg₁_ev : C.program.eval z g₁ = !su₁.ctrlVal := by
                          rw [← hs1_nc]; exact s1.eval_ctrl z (by rw [B2Program.trace_input, hzx, hs1_ctrl])
                        have hu₁_ev : C.program.eval z u₁ = xor su₁.passNeg (C.program.eval z h) := by
                          have hp := su₁.eval_pass z (by rw [B2Program.trace_gate]; exact hg₁_ev)
                          rwa [hwo_u₁, B2Program.trace_gate] at hp
                        rw [s2.eval_ord z, hwo_g₂, B2Program.trace_gate, B2Program.trace_input,
                          hu₁_ev, sh.eval_ord z, B2Program.trace_gate, hg₀_pass_x z hzx]
                        simp only [Bool.false_xor]; rfl)
                  exact hdouble_zero_4 x hxU (!cL₀) g₁ u₁ h Q₁
                    hg₁_ex_ne.symm (by omega) hh_ex_ne_g₀.symm (by omega) hh_ne_g₁.symm (by omega)
                    hu₁_not_out hh_not_out hQ₁_lin hQ₁_tr
                    (Or.inl (by rw [hQ₁_ne g₀ hg₂_ex_ne.symm]; exact hg₀_l))
                    (by rw [hQ₁_ne g₁ hB2]; exact hg₁_ex_r)
                    (fun v => by
                      by_cases hv2 : v = g₂
                      · subst hv2; rw [hQ₁_g₂]; refine ⟨by simp, fun hEq => ?_⟩
                        have hlt := sh.other_lt; dsimp only [w_h] at hEq; rw [hEq] at hlt
                        change u₁.val < h.val at hlt; omega
                      · rw [hQ₁_ne v hv2]
                        exact ⟨fun hl => hv2 (hall_ru₁ v (Or.inl hl)), fun hr => hv2 (hall_ru₁ v (Or.inr hr))⟩)
                    (fun v hv1 => by
                      by_cases hv2 : v = g₂
                      · subst hv2; rw [hQ₁_g₂]; refine ⟨by simp, fun hEq => ?_⟩
                        have hlt := sh.other_lt; dsimp only [w_h] at hEq; rw [hEq] at hlt; exact lt_irrefl _ hlt
                      · rw [hQ₁_ne v hv2]
                        exact ⟨fun hl => hv1 (hall_rh v (Or.inl hl)), fun hr => hv1 (hall_rh v (Or.inr hr))⟩)
                -- **Branch B3D-G6'': `readers(h) = {u₂}` and `readers(u₂) = {g₁}`**
                by_cases hG6p2 : (∀ r : Fin C.size,
                    ((C.program.lines r).left = .gate h ∨ (C.program.lines r).right = .gate h) → r = u₂) ∧
                    (∀ r : Fin C.size,
                    ((C.program.lines r).left = .gate u₂ ∨ (C.program.lines r).right = .gate u₂) → r = g₁)
                · rcases hG6p2 with ⟨hall_rh, hall_ru₂⟩
                  obtain ⟨rh0, hrh0⟩ := (hN2 h).resolve_left hh_not_out
                  have hu₂_reads_h : (C.program.lines u₂).left = .gate h ∨ (C.program.lines u₂).right = .gate h := by
                    have heq := hall_rh rh0 hrh0; subst heq; exact hrh0
                  have hh_lt_u₂ : h.val < u₂.val := by
                    rcases hu₂_reads_h with hl | hr
                    · have hlt := C.program.lines_left_lt u₂; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt u₂; rw [hr] at hlt; exact hlt
                  have hu₂_not_out : C.outputs 0 ≠ .gate u₂ := by
                    intro ho
                    have hboth : (S2.env (C.program.lines u₂).left = .const s2.majVal ∧
                        S2.env (C.program.lines u₂).right = .const sh.majVal) ∨
                        (S2.env (C.program.lines u₂).left = .const sh.majVal ∧
                        S2.env (C.program.lines u₂).right = .const s2.majVal) := by
                      rcases hu₂_ex_r with h2l | h2r
                      · rcases hu₂_reads_h with hhl | hhr
                        · exfalso; rw [h2l] at hhl; exact hh_ne_g₂ (B2Wire.gate.inj hhl).symm
                        · left; rw [h2l, hhr]; exact ⟨hg₂_2c, hh_2c⟩
                      · rcases hu₂_reads_h with hhl | hhr
                        · right; rw [hhl, h2r]; exact ⟨hh_2c, hg₂_2c⟩
                        · exfalso; rw [h2r] at hhr; exact hh_ne_g₂ (B2Wire.gate.inj hhr).symm
                    rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · obtain ⟨cu, _, hcu⟩ := b2_const_both_46 _ C.program u₂ _ _ h1 h2
                      rw [ho, hcu] at hout2_nc; cases hout2_nc
                    · obtain ⟨cu, _, hcu⟩ := b2_const_both_46 _ C.program u₂ _ _ h1 h2
                      rw [ho, hcu] at hout2_nc; cases hout2_nc
                  obtain ⟨rv0, hrv0⟩ := (hN2 u₂).resolve_left hu₂_not_out
                  have hg₁_reads_u₂ : (C.program.lines g₁).left = .gate u₂ ∨ (C.program.lines g₁).right = .gate u₂ := by
                    have heq := hall_ru₂ rv0 hrv0; subst heq; exact hrv0
                  have hu₂_lt_g₁ : u₂.val < g₁.val := by
                    rcases hg₁_reads_u₂ with hl | hr
                    · have hlt := C.program.lines_left_lt g₁; rw [hl] at hlt; exact hlt
                    · have hlt := C.program.lines_right_lt g₁; rw [hr] at hlt; exact hlt
                  let w_h := otherWire46 (C.program.lines h) (.gate g₀)
                  have hwh_lt_g₁ : b2WireLt w_h g₁ := by
                    have hlt := sh.other_lt
                    cases hw : w_h with
                    | input _ => trivial
                    | gate w => dsimp only [w_h] at hw; rw [hw] at hlt; exact lt_trans hlt (lt_trans hh_lt_u₂ hu₂_lt_g₁)
                  have hwo_u₂ : otherWire46 (C.program.lines u₂) (.gate g₂) = .gate h := by
                    rcases (su₂.ports_iff (.gate h)).mp hu₂_reads_h with heq | heq
                    · exact absurd (B2Wire.gate.inj heq) hh_ne_g₂
                    · exact heq.symm
                  have hwo_g₁ : otherWire46 (C.program.lines g₁) (.input x) = .gate u₂ := by
                    rcases (s1.ports_iff (.gate u₂)).mp hg₁_reads_u₂ with heq | heq
                    · cases heq
                    · exact heq.symm
                  obtain ⟨Q₁, op₁', _, hQ₁_tr, hQ₁_g₁, hQ₁_ne, hQ₁_lin⟩ :=
                    b2_replace_shared_and_on_46 (fun z => z y = !cR₀) C.program g₁ (.input x) w_h
                      trivial hwh_lt_g₁ s1.ordOp sh.ordOp s1.ordOp_and sh.ordOp_and false su₂.passNeg neg₀_y
                      (fun z hzy => by
                        have hg₂_ev : C.program.eval z g₂ = !su₂.ctrlVal := by
                          rw [← hs2_nc]; exact s2.eval_ctrl z (by rw [B2Program.trace_input, hzy, hs2_ctrl])
                        have hu₂_ev : C.program.eval z u₂ = xor su₂.passNeg (C.program.eval z h) := by
                          have hp := su₂.eval_pass z (by rw [B2Program.trace_gate]; exact hg₂_ev)
                          rwa [hwo_u₂, B2Program.trace_gate] at hp
                        rw [s1.eval_ord z, hwo_g₁, B2Program.trace_gate, B2Program.trace_input,
                          hu₂_ev, sh.eval_ord z, B2Program.trace_gate, hg₀_pass_y z hzy]
                        simp only [Bool.false_xor]; rfl)
                  exact hdouble_zero_4 y hyU (!cR₀) g₂ u₂ h Q₁
                    hg₂_ex_ne.symm (by omega) hh_ex_ne_g₀.symm (by omega) hh_ne_g₂.symm (by omega)
                    hu₂_not_out hh_not_out hQ₁_lin hQ₁_tr
                    (Or.inr (by rw [hQ₁_ne g₀ hg₁_ex_ne.symm]; exact hg₀_r))
                    (by rw [hQ₁_ne g₂ (Ne.symm hB2)]; exact hg₂_ex_r)
                    (fun v => by
                      by_cases hv1 : v = g₁
                      · subst hv1; rw [hQ₁_g₁]; refine ⟨by simp, fun hEq => ?_⟩
                        have hlt := sh.other_lt; dsimp only [w_h] at hEq; rw [hEq] at hlt
                        change u₂.val < h.val at hlt; omega
                      · rw [hQ₁_ne v hv1]
                        exact ⟨fun hl => hv1 (hall_ru₂ v (Or.inl hl)), fun hr => hv1 (hall_ru₂ v (Or.inr hr))⟩)
                    (fun v hv2 => by
                      by_cases hv1 : v = g₁
                      · subst hv1; rw [hQ₁_g₁]; refine ⟨by simp, fun hEq => ?_⟩
                        have hlt := sh.other_lt; dsimp only [w_h] at hEq; rw [hEq] at hlt; exact lt_irrefl _ hlt
                      · rw [hQ₁_ne v hv1]
                        exact ⟨fun hl => hv2 (hall_rh v (Or.inl hl)), fun hr => hv2 (hall_rh v (Or.inr hr))⟩)
                -- **2-Variable Fallback `(x := !cL₀, y := !cR₀)`: `7 ≤ S2.eliminated.card`!**
                push Not at h1b1 h1b2
                have h7 : 7 ≤ S2.eliminated.card :=
                  b2_case3D_two_var_ge_seven_46 C.program (C.outputs 0)
                    (fun u => ⟨(hN1 u).1, hallAnd u⟩) hN2 hN3
                    g₀ g₁ g₂ h u₁ u₂ x y hxy rfl hg₀_l hg₀_r
                    hg₁_ex_ne hg₂_ex_ne hh_ex_ne_g₀ hB2 hh_ne_g₁ hh_ne_g₂
                    honly_x honly_y honly_g₀ honly_g₁ honly_g₂
                    h1a1 h1a2 h1b1 h1b2 h1b3 h1c1 h1c2
                    (!cL₀) (!cR₀) (!maj₀) s1.majVal s2.majVal sh.majVal
                    hout2_nc hg₀_2c hg₁_2c hg₂_2c hh_2c
                    (su₁.sym_nonctrl_other_const _ (by rw [← hs1_nc]; exact hg₁_2c))
                    (su₂.sym_nonctrl_other_const _ (by rw [← hs2_nc]; exact hg₂_2c))
                    hG6 hG6p1 hG6p2
                have hy_er : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
                have hU2_card : ((U.erase x).erase y).card = U.card - 2 := by
                  rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxU]; omega
                by_cases hU286_eq : U.card = 286
                · have h283 : 283 ≤ C2'.size := by
                    have hb284 := (p521_subcube_base_size_and_output (by omega) b2' C2' hC2'comp).2.1
                    omega
                  omega
                · have hih := ih_s C2'.size (by omega) ((U.erase x).erase y)
                    (Function.update (Function.update bg x (!cL₀)) y (!cR₀)) b2' C2' rfl
                    (by omega) hC2'lin hC2'comp
                  omega
              · -- **(N3) Fires: shared wire `w` between parent `v` and child `u` → strictly smaller `progWireRankSum`!**
                push Not at hN3
                obtain ⟨v, u, w, hv_w, hu_v, hu_w_raw⟩ := hN3
                have hu_w : (C.program.lines u).left = w ∨ (C.program.lines u).right = w := by
                  by_cases hL : (C.program.lines u).left = w
                  · exact Or.inl hL
                  · exact Or.inr (hu_w_raw hL)
                have hv_lt_u : v.val < u.val := by
                  rcases hu_v with hl | hr
                  · have hlt := C.program.lines_left_lt u; rw [hl] at hlt; exact hlt
                  · have hlt := C.program.lines_right_lt u; rw [hr] at hlt; exact hlt
                obtain ⟨sv⟩ := b2_andGate_port_spec_46 C.program v w (hN1 v).1 (hallAnd v) hv_w
                obtain ⟨su⟩ := b2_andGate_port_spec_46 C.program u w (hN1 u).1 (hallAnd u) hu_w
                have hw_ne_gv : w ≠ .gate v := fun heq => by
                  rcases hv_w with hl | hr
                  · have hlt := C.program.lines_left_lt v; rw [hl, heq] at hlt; exact lt_irrefl _ hlt
                  · have hlt := C.program.lines_right_lt v; rw [hr, heq] at hlt; exact lt_irrefl _ hlt
                have hsu_other : otherWire46 (C.program.lines u) w = .gate v := by
                  rcases (su.ports_iff (.gate v)).mp hu_v with heq | heq
                  · exact absurd heq.symm hw_ne_gv
                  · exact heq.symm
                let w_o := otherWire46 (C.program.lines v) w
                have hw_lt_u : b2WireLt w u := by
                  rcases hu_w with hl | hr
                  · have h := C.program.lines_left_lt u; rwa [hl] at h
                  · have h := C.program.lines_right_lt u; rwa [hr] at h
                have hwo_lt_u : b2WireLt w_o u := by
                  have hlt := sv.other_lt
                  cases hw : w_o with
                  | input _ => trivial
                  | gate g => dsimp only [w_o] at hw; rw [hw] at hlt; exact lt_trans hlt hv_lt_u
                obtain ⟨Q, op', _, hQ_tr, hQ_u, hQ_ne, hQ_lin⟩ :=
                  b2_replace_shared_and_on_46 (fun _ => True) C.program u w w_o hw_lt_u hwo_lt_u
                    su.ordOp sv.ordOp su.ordOp_and sv.ordOp_and false false false
                    (fun z _ => by
                      rw [su.eval_ord z, hsu_other, B2Program.trace_gate, sv.eval_ord z]
                      simp only [w_o, Bool.false_xor])
                let C' : B2Circuit 521 1 := ⟨C.size, Q, C.outputs⟩
                have hr_lt : progWireRankSum Q < r := by
                  rw [← hr]; unfold progWireRankSum
                  have hsumQ := Finset.add_sum_erase Finset.univ
                    (fun z : Fin C.size => wireRank46 (Q.lines z).left + wireRank46 (Q.lines z).right)
                    (Finset.mem_univ u)
                  have hsumP := Finset.add_sum_erase Finset.univ
                    (fun z : Fin C.size => wireRank46 (C.program.lines z).left + wireRank46 (C.program.lines z).right)
                    (Finset.mem_univ u)
                  have hrest : ∑ z ∈ Finset.univ.erase u,
                      (wireRank46 (Q.lines z).left + wireRank46 (Q.lines z).right) =
                      ∑ z ∈ Finset.univ.erase u,
                      (wireRank46 (C.program.lines z).left + wireRank46 (C.program.lines z).right) :=
                    Finset.sum_congr rfl fun z hz => by rw [hQ_ne z (Finset.mem_erase.mp hz).1]
                  have hwo_rank : wireRank46 w_o < wireRank46 (B2Wire.gate (n := 521) v) :=
                    wireRank46_lt_gate w_o v sv.other_lt
                  have hu_ports : ((C.program.lines u).left = w ∧ (C.program.lines u).right = .gate v) ∨
                      ((C.program.lines u).left = .gate v ∧ (C.program.lines u).right = w) := by
                    rcases hu_w with hL | hR
                    · left; refine ⟨hL, ?_⟩
                      rcases hu_v with hvL | hvR
                      · exfalso; rw [hL] at hvL; exact hw_ne_gv hvL
                      · exact hvR
                    · right; refine ⟨?_, hR⟩
                      rcases hu_v with hvL | hvR
                      · exact hvL
                      · exfalso; rw [hR] at hvR; exact hw_ne_gv hvR
                  rw [← hsumQ, ← hsumP, hrest, hQ_u]
                  dsimp only
                  rcases hu_ports with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
                exact ih_r (progWireRankSum Q) hr_lt b C' hsz rfl
                  (by unfold B2Circuit.linearGateCount at hlin; change Q.linearGateCount = 0; omega)
                  (fun z hz => by change Q.trace z (C.outputs 0) = _; rw [hQ_tr z trivial]; exact hcomp z hz)
            · -- **(N2) Fires: dead non-output gate `u` → strictly smaller `C'.size < s`!**
              push Not at hN2
              obtain ⟨u, hu_not_out, hu_dead⟩ := hN2
              obtain ⟨k, hk, Q, ρ, hρ_ev, _, hQ_lin, _⟩ :=
                b2_exists_deleteDeadGate C.program u (by decide : 0 < 521) hu_dead
              let C' : B2Circuit 521 1 := ⟨k, Q, fun _ => ρ (C.outputs 0)⟩
              have hC'lin : C'.linearGateCount = 0 := by
                unfold B2Circuit.linearGateCount at hlin; change Q.linearGateCount = 0; omega
              have hC'comp : ∀ z, OnSubcube521 U bg z → C'.eval z 0 = xor b (isValidP521XBool521 z) := by
                intro z hz; change Q.trace z (ρ (C.outputs 0)) = _
                rw [hρ_ev z (C.outputs 0) hu_not_out]; exact hcomp z hz
              have hih := ih_s k (by omega) U bg b C' rfl hU hC'lin hC'comp
              change 7 * (U.card - 285) + 572 ≤ 2 * k at hih; omega
          · -- **(N1) Fires: some gate has `left = right`, `!isEssentialB2Op`, or reads `a ∉ U` → strictly smaller `SN.size < s`!**
            let SN := b2SimplifyProgram (b2SubcubeInMap U bg) C.program
            have hcons := b2SimplifyProgramOv_size_add_eliminated (b2SubcubeInMap U bg) (fun _ => none) C.program
            change SN.size + SN.eliminated.card = C.size at hcons
            have helim_pos : 1 ≤ SN.eliminated.card := by
              push Not at hN1
              obtain ⟨u, hu_bad⟩ := hN1
              by_cases h1 : (C.program.lines u).left ≠ (C.program.lines u).right
              · by_cases h2 : isEssentialB2Op (C.program.lines u).op = true
                · have h34 := hu_bad h1 h2
                  by_cases h3 : ∀ a : Fin 521, (C.program.lines u).left = .input a → a ∈ U
                  · obtain ⟨a, ha_r, ha_notU⟩ := h34 h3
                    have ha_c : SN.env (.input a) = .const (bg a) :=
                      b2SimplifyProgramOv_env_input_const (b2SubcubeInMap U bg) a (bg a)
                        (by simp [b2SubcubeInMap, ha_notU]) (fun _ => none) C.program
                    exact Finset.card_pos.mpr ⟨u, b2_elim_of_const_wire_46 _ C.program u (.input a) (bg a) (Or.inr ha_r) ha_c⟩
                  · push Not at h3
                    obtain ⟨a, ha_l, ha_notU⟩ := h3
                    have ha_c : SN.env (.input a) = .const (bg a) :=
                      b2SimplifyProgramOv_env_input_const (b2SubcubeInMap U bg) a (bg a)
                        (by simp [b2SubcubeInMap, ha_notU]) (fun _ => none) C.program
                    exact Finset.card_pos.mpr ⟨u, b2_elim_of_const_wire_46 _ C.program u (.input a) (bg a) (Or.inl ha_l) ha_c⟩
                · have h2f : isEssentialB2Op (C.program.lines u).op = false :=
                    Bool.eq_false_iff.mpr h2
                  exact Finset.card_pos.mpr ⟨u, b2SimplifyProgram_elim_of_dup_or_nonessential _ C.program u (Or.inr h2f)⟩
              · push Not at h1
                exact Finset.card_pos.mpr ⟨u, b2SimplifyProgram_elim_of_dup_or_nonessential _ C.program u (Or.inl h1)⟩
            have hsound : ∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
                (SN.env (C.outputs 0)).eval SN.program z = xor b (isValidP521XBool521 z) := by
              intro z hz
              have h := b2SimplifyProgramOv_sound (b2SubcubeInMap U bg) (fun _ => none) C.program z
                (fun _ _ h => by cases h) (C.outputs 0)
              rw [b2SubcubeInMap_eval U bg z hz] at h
              exact h.trans (hcomp z hz)
            cases hout : SN.env (C.outputs 0) with
            | const c =>
                exfalso
                obtain ⟨⟨z₁, z₂, hz₁, hz₂, hsep⟩, _⟩ := p521_subcube_base_size_and_output (by omega) b C hcomp
                have h1 := hsound z₁ hz₁; rw [hout, B2SymWire.eval] at h1
                have h2 := hsound z₂ hz₂; rw [hout, B2SymWire.eval] at h2
                exact hsep (bool_xor_inj (h1.symm.trans h2))
            | wire neg w' =>
                let C' : B2Circuit 521 1 := ⟨SN.size, SN.program, fun _ => w'⟩
                have hC'lin : C'.linearGateCount = 0 := by
                  have hl := b2SimplifyProgramOv_linear_add_eliminated (b2SubcubeInMap U bg) (fun _ => none) C.program
                  change SN.program.linearGateCount + _ = C.program.linearGateCount at hl
                  unfold B2Circuit.linearGateCount at hlin; change SN.program.linearGateCount = 0; omega
                have hC'comp : ∀ z, OnSubcube521 U bg z → C'.eval z 0 = xor (xor b neg) (isValidP521XBool521 z) := by
                  intro z hz; have h := hsound z hz; rw [hout, B2SymWire.eval] at h
                  change SN.program.trace z w' = _
                  have h2 := (bool_xor_eq_iff neg (SN.program.trace z w') _).mp h
                  rw [h2]; cases b <;> cases neg <;> cases isValidP521XBool521 z <;> rfl
                have hih := ih_s SN.size (by omega) U bg (xor b neg) C' rfl hU hC'lin hC'comp
                change 7 * (U.card - 285) + 572 ≤ 2 * SN.size at hih; omega

/-! ### 2.6 Headline `U₂` Breakthrough Past `2n = 1,042` (`1,112 ≤ binaryGateCount C` & `1,121 ≤ C.size`)
& Sharp Razborov–Rudich Non-Naturality at `s = 1,111` -/

/-- **Zero-Linear `B₂` Breakthrough Past `2n = 1,042` (`1,112 ≤ C.size`):**
Every zero-linear `B2Circuit 521 1` computing `xor b isValidP521XBool521` has `1,112 ≤ C.size`
(`+313` gates past Shield 43's `799`, and `+70` gates past `2n = 1,042`!). -/
theorem p521_isValidP521X_b2_noLinear_size_ge_1112 (b : Bool) (C : B2Circuit 521 1)
    (hlin : C.linearGateCount = 0)
    (hcomp : ∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) :
    1112 ≤ C.size := by
  have hcard : (Finset.univ : Finset (Fin 521)).card = 521 := by simp
  have h2 := p521_subcube_allAnd_two_mul_size_ge C.size Finset.univ (fun _ => false) b C rfl
    (by omega) hlin (fun z _ => hcomp z)
  rw [hcard] at h2
  omega

private def inMapMask46 (mask : Fin 521 → Bool) : Fin 521 → B2SymWire 521 0 :=
  fun i => .wire (mask i) (.input i)

private def symEnv521_46 {g s : ℕ} (env : B2Wire 521 g → B2SymWire 521 s) :
    B2SymWire 521 g → B2SymWire 521 s
  | .const c => .const c
  | .wire neg w =>
      match env w with
      | .const c => .const (xor neg c)
      | .wire neg' w' => .wire (xor neg neg') w'

private lemma symEnv521_46_eval {g s : ℕ} (P : B2Program 521 g) (Q : B2Program 521 s)
    (env : B2Wire 521 g → B2SymWire 521 s) (xbQ xbP : Fin 521 → Bool)
    (hsound : ∀ w, (env w).eval Q xbQ = P.trace xbP w) (sw : B2SymWire 521 g) :
    (symEnv521_46 env sw).eval Q xbQ = sw.eval P xbP := by
  cases sw with
  | const _ => rfl
  | wire neg w =>
      unfold symEnv521_46
      have h := hsound w
      cases he : env w with
      | const c =>
          rw [he, B2SymWire.eval] at h
          simp only [he, B2SymWire.eval, ← h]
      | wire neg' w' =>
          rw [he, B2SymWire.eval] at h
          simp only [he, B2SymWire.eval, ← h]
          cases neg <;> cases neg' <;> cases P.trace xbP w <;> cases Q.trace xbQ w' <;> simp_all

/-- Every XOR-input-shifted literal `NIST P-521` `x`-validity predicate
`x ↦ isValidP521XBool521 (fun i => xor (mask i) (x i))` requires `≥ 1,112` binary gates in ANY
raw `Cslib` De Morgan `BoolCircuit 521 1`! -/
theorem p521_xorShifted_u2_binaryGateCount_ge_1112 (mask : Fin 521 → Bool) (C : BoolCircuit 521 1)
    (hcomp : ∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 (fun i => xor (mask i) (x i))) :
    1112 ≤ binaryGateCount C := by
  let acc := boolProgramToB2Acc C.program
  have hacc_le : acc.size ≤ binaryGateCount C := boolProgramToB2Acc_size_le C.program
  have hall : ∀ u : Fin acc.size, isAndTypeB2Op (acc.program.lines u).op = true :=
    boolProgramToB2Acc_allAndType C.program
  have hacc_lin0 : acc.program.linearGateCount = 0 := by
    unfold B2Program.linearGateCount B2Program.linearGates
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; rw [andType_not_linear_46 (hall u)]; decide
  let S := b2SimplifyProgram (inMapMask46 mask) acc.program
  have hS_le : S.size ≤ acc.size := by
    have h := b2SimplifyProgramOv_size_add_eliminated (inMapMask46 mask) (fun _ => none) acc.program
    change S.size + _ = acc.size at h; omega
  have hS_lin0 : S.program.linearGateCount = 0 := by
    have h := b2SimplifyProgramOv_linear_add_eliminated (inMapMask46 mask) (fun _ => none) acc.program
    change S.program.linearGateCount + _ = acc.program.linearGateCount at h; omega
  let outSym := symEnv521_46 S.env (acc.env (C.outputs 0))
  have hsound : ∀ z : Fin 521 → Bool, outSym.eval S.program z = isValidP521XBool521 z := by
    intro z
    have h1 : outSym.eval S.program z =
        (acc.env (C.outputs 0)).eval acc.program (fun i => xor (mask i) (z i)) := by
      refine symEnv521_46_eval acc.program S.program S.env z (fun i => xor (mask i) (z i)) (fun w => ?_) _
      have h := b2SimplifyProgramOv_sound (inMapMask46 mask) (fun _ => none) acc.program z
        (fun _ _ h => by cases h) w
      have hmap : (fun i => (inMapMask46 mask i).eval .empty z) = (fun i => xor (mask i) (z i)) := by
        funext i; simp [inMapMask46, B2SymWire.eval, B2Program.trace]
      rwa [hmap] at h
    have h2 : (acc.env (C.outputs 0)).eval acc.program (fun i => xor (mask i) (z i)) =
        evalBool C (fun i => xor (mask i) (z i)) 0 :=
      boolProgramToB2Acc_sound C.program (fun i => xor (mask i) (z i)) (C.outputs 0)
    have h3 := hcomp (fun i => xor (mask i) (z i))
    have hinv : (fun i => xor (mask i) (xor (mask i) (z i))) = z := by
      funext i; cases mask i <;> cases z i <;> rfl
    rw [hinv] at h3
    exact (h1.trans h2).trans h3
  cases hout : outSym with
  | const c =>
      exfalso
      have hU : 284 ≤ (Finset.univ : Finset (Fin 521)).card := by simp
      obtain ⟨z, _, hsep⟩ := p521_subcube_coord_essential (bg := fun _ => false) hU (Finset.mem_univ ⟨0, by decide⟩)
      have h0 := hsound (Function.update z ⟨0, by decide⟩ false)
      have h1 := hsound (Function.update z ⟨0, by decide⟩ true)
      rw [hout, B2SymWire.eval] at h0 h1
      exact hsep (h0.symm.trans h1)
  | wire neg w' =>
      let C_b2 : B2Circuit 521 1 := ⟨S.size, S.program, fun _ => w'⟩
      have hCb2_lin : C_b2.linearGateCount = 0 := hS_lin0
      have hCb2_comp : ∀ z : Fin 521 → Bool, C_b2.eval z 0 = xor neg (isValidP521XBool521 z) := by
        intro z
        have h := hsound z; rw [hout, B2SymWire.eval] at h
        change S.program.trace z w' = _
        exact (bool_xor_eq_iff neg (S.program.trace z w') _).mp h
      have h1112 := p521_isValidP521X_b2_noLinear_size_ge_1112 neg C_b2 hCb2_lin hCb2_comp
      change 1112 ≤ S.size at h1112
      omega

/-- **HEADLINE 46D — Raw `Cslib` `U₂` Binary-Gate Breakthrough Past `2n = 1,042` on Literal
`NIST P-521` Curve Membership (`1,112 ≤ binaryGateCount C`, `+313` Past Shield 43's `799`!):** -/
theorem p521_isValidP521X_u2_binaryGateCount_ge_1112 (C : BoolCircuit 521 1)
    (hcomp : ∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 x) :
    1112 ≤ binaryGateCount C :=
  p521_xorShifted_u2_binaryGateCount_ge_1112 (fun _ => false) C (fun x => by simpa using hcomp x)

/-- **HEADLINE 46E — Raw `Cslib` `U₂` Total-Size Breakthrough Past `2n = 1,042` on Literal
`NIST P-521` Curve Membership (`1,121 ≤ C.size`, `+313` Past Shield 43's `808`!):**
Stacks `1,112 ≤ binaryGateCount C` with Shield 32's sharp Markov floor `9 ≤ notGateCount C`! -/
theorem p521_isValidP521X_u2_size_ge_1121 (C : BoolCircuit 521 1)
    (hcomp : ∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 x) :
    1121 ≤ C.size := by
  have hbin := p521_isValidP521X_u2_binaryGateCount_ge_1112 C hcomp
  have hnot := (p521_isValidP521X_circuit_depth_and_size_floor C hcomp).2.2.2.1
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

/-- **The XOR-Shifted `NIST P-521` Curve-Membership Family (`521 → 1`) for Sharp Razborov–Rudich
Non-Naturality at `s = 1,111` (Strictly Above `2n = 1,042`!):** -/
def IsXorShiftedP521XPred521 (f : NaturalProofs.TruthTable 521) : Prop :=
  ∃ mask : Fin 521 → Bool, f = fun x => isValidP521XBool521 (fun i => xor (mask i) (x i))

theorem isValidP521XBool521_mem_xorShiftedFamily :
    IsXorShiftedP521XPred521 isValidP521XBool521 :=
  ⟨fun _ => false, by funext x; simp⟩

theorem xorShiftedP521XFamily_isUseful_1111 :
    NaturalProofs.IsUseful IsXorShiftedP521XPred521 1111 := by
  rintro f ⟨C, hCsize, hCcomp⟩ ⟨mask, rfl⟩
  have h1112 : 1112 ≤ binaryGateCount C :=
    p521_xorShifted_u2_binaryGateCount_ge_1112 mask C (fun x => hCcomp x)
  have hle : binaryGateCount C ≤ C.size := binaryGateCount_le_size C
  omega

private lemma card_filter_le_of_surj46 {α β : Type*} [Fintype α] [Fintype β]
    (P : β → Prop) [DecidablePred P] (f : α → β) (h : ∀ b, P b → ∃ a, f a = b) :
    (Finset.univ.filter P).card ≤ Fintype.card α := by
  classical
  have hsub : (Finset.univ.filter P) ⊆ (Finset.univ : Finset α).image f := by
    intro b hb
    rcases h b (Finset.mem_filter.mp hb).2 with ⟨a, rfl⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  calc (Finset.univ.filter P).card
      ≤ ((Finset.univ : Finset α).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset α).card := Finset.card_image_le
    _ = Fintype.card α := Finset.card_univ

private lemma not_isLarge_of_card_lt46 {m a b : ℕ} (P : NaturalProofs.TruthTable m → Prop)
    (ha : a + b ≤ 2 ^ m)
    (hcard : open Classical in (Finset.univ.filter P).card < 2 ^ b) :
    ¬ NaturalProofs.IsLarge P 1 (2 ^ a) := by
  unfold NaturalProofs.IsLarge
  intro hlarge
  have hcard_tt : Fintype.card (NaturalProofs.TruthTable m) = 2 ^ (2 ^ m) := by
    unfold NaturalProofs.TruthTable
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [one_mul, hcard_tt] at hlarge
  have h1 : 2 ^ a * (open Classical in (Finset.univ.filter P).card) < 2 ^ (a + b) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hcard (Nat.two_pow_pos a)
  have h2 : 2 ^ (a + b) ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) ha
  exact absurd (lt_of_le_of_lt (le_trans h2 hlarge) h1) (lt_irrefl _)

theorem xorShiftedP521XFamily_card_le_two_pow_521 :
    open Classical in
    (Finset.univ.filter IsXorShiftedP521XPred521).card ≤ 2 ^ 521 := by
  open Classical in
  have hle : (Finset.univ.filter IsXorShiftedP521XPred521).card ≤
      Fintype.card (Fin 521 → Bool) :=
    card_filter_le_of_surj46 IsXorShiftedP521XPred521
      (fun mask : Fin 521 → Bool => fun x => isValidP521XBool521 (fun i => xor (mask i) (x i)))
      (fun _ ⟨mask, hf⟩ => ⟨mask, hf.symm⟩)
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle

theorem xorShiftedP521XFamily_not_isLarge_two_pow_521 :
    ¬ NaturalProofs.IsLarge IsXorShiftedP521XPred521 1 (2 ^ 521) := by
  have h1043_le : 521 + 522 ≤ 2 ^ 521 :=
    le_trans (by decide : 521 + 522 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by decide : 11 ≤ 521))
  have hlt : (open Classical in (Finset.univ.filter IsXorShiftedP521XPred521).card) < 2 ^ 522 :=
    lt_of_le_of_lt xorShiftedP521XFamily_card_le_two_pow_521
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 521 < 522))
  exact not_isLarge_of_card_lt46 IsXorShiftedP521XPred521 h1043_le hlt

theorem xorShiftedP521XFamily_not_natural_1111 (t : ℕ) :
    ¬ NaturalProofs.IsNaturalProperty IsXorShiftedP521XPred521 1 (2 ^ 521) t 1111 :=
  fun hnat => xorShiftedP521XFamily_not_isLarge_two_pow_521 hnat.1

end Section2U2Beyond2n


/-! ============================================================================
## Section 3: Multi-Output `NIST P-521` ECDLP (`1043 → 521`) Breakthroughs
1. Horizontal-Line Valid-Point Monotone Markov `NOT`-Gate Floor (`1 ≤ notGateCount C`) &
   `1,565 ≤ C.size` on Canonical `521`-Bit `NIST P-521` ECDLP (`SolvesP521CanonicalNonzero` &
   `SolvesP521Canonical`), Strictly Past Shield 43's `1,564`!
2. Unrestricted Full-16-Gate `B₂` Multiplicative Complexity (`519 ≤ C.nonlinearGateCount`) &
   Total Gate Floor (`1,041 ≤ C.size`) on `SolvesP521ExactB2` (`XOR`/`XNOR` Allowed!).
============================================================================ -/

section Section3MultiOutputECDLP

set_option exponentiation.threshold 522

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.ConcreteCircuitPush3
open RhoFloor.ConcreteCircuitPush5
open RhoFloor.ConcreteCircuitPush6
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521GateElimBeyond782Floor
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521GateWallBreakthrough

/-! ### 3.1 Horizontal-Line Valid-Point Monotone Markov `NOT`-Gate Floor (`1 ≤ notGateCount C` & `1,565 ≤ C.size`) -/

/-- Canonical `521`-bit `NIST P-521` ECDLP solver: outputs the canonical discrete logarithm
`k.val ∈ [0, p521_n)` on every scalar `k : ZMod p521_n`. -/
def SolvesP521Canonical (C : BoolCircuit 1043 521) : Prop :=
  ∀ k : ZMod p521_n,
    decodeNat (evalBool C (encodeP521Point (zmodSMul p521_n k p521_G))) = k.val

/-- Nonzero-scalar canonical `521`-bit `NIST P-521` ECDLP solver (`1 ≤ k.val < p521_n`). -/
def SolvesP521CanonicalNonzero (C : BoolCircuit 1043 521) : Prop :=
  ∀ k : ZMod p521_n, k ≠ 0 →
    decodeNat (evalBool C (encodeP521Point (zmodSMul p521_n k p521_G))) = k.val

theorem SolvesP521Canonical.toNonzero {C : BoolCircuit 1043 521}
    (h : SolvesP521Canonical C) : SolvesP521CanonicalNonzero C :=
  fun k _ => h k

theorem SolvesP521Canonical.toExact {C : BoolCircuit 1043 521}
    (h : SolvesP521Canonical C) : SolvesP521Exact C := by
  intro k
  unfold solvesP521At
  rw [h k, ZMod.natCast_zmod_val]

theorem SolvesP521CanonicalNonzero.toExactNonzero {C : BoolCircuit 1043 521}
    (h : SolvesP521CanonicalNonzero C) : SolvesP521ExactNonzero C := by
  intro k hk
  unfold solvesP521At
  rw [h k hk, ZMod.natCast_zmod_val]

private def p521HLineX0 : ℕ := 0x40000

private def p521HLineX1 : ℕ :=
  0x1c7208e8093104b890239e3b381d875d6d089d09cab91ac1bc90745086434714c0154f4530be7ced1ea31b094187c40dbf54abbe22bd572b62b7c21269763d4ade0

private def p521HLineY0 : ℕ :=
  0x107128e15f023aad26369f033e13847203e9c0bfd857bdb5f5d3df15db2aae5235850f72de94cdd7bf1b18bbf0074ec12785472a912131b78047946db05a548a877

private lemma p521HLine_bounds_and_mask :
    p521HLineX0 < p521_p ∧ p521HLineX1 < p521_p ∧ p521HLineY0 < p521_p ∧
    p521HLineX0 ≠ p521HLineX1 ∧
    (p521HLineX0 &&& p521HLineX1) = p521HLineX0 ∧
    (p521HLineY0 ^ 2 + 3 * p521HLineX0) % p521_p = (p521HLineX0 ^ 3 + p521_b) % p521_p ∧
    (p521HLineY0 ^ 2 + 3 * p521HLineX1) % p521_p = (p521HLineX1 ^ 3 + p521_b) % p521_p := by
  decide

private lemma zmod_p521_eq_of_mod_eq {a b : ℕ} (h : a % p521_p = b % p521_p) :
    (a : ZMod p521_p) = (b : ZMod p521_p) := by
  rw [← ZMod.natCast_mod a p521_p, ← ZMod.natCast_mod b p521_p, h]

private lemma p521_affCurve_nonsingular_of_nat_mod {x y : ℕ}
    (h : (y ^ 2 + 3 * x) % p521_p = (x ^ 3 + p521_b) % p521_p) :
    p521_affCurve.Nonsingular (x : ZMod p521_p) (y : ZMod p521_p) := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  have ha1 : p521_affCurve.a₁ = 0 := rfl
  have ha2 : p521_affCurve.a₂ = 0 := rfl
  have ha3 : p521_affCurve.a₃ = 0 := rfl
  have ha4 : p521_affCurve.a₄ = (-3 : ZMod p521_p) := rfl
  have ha6 : p521_affCurve.a₆ = (p521_b : ZMod p521_p) := rfl
  rw [ha1, ha2, ha3, ha4, ha6]
  have hz : (y : ZMod p521_p) ^ 2 + 3 * (x : ZMod p521_p) =
      (x : ZMod p521_p) ^ 3 + (p521_b : ZMod p521_p) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      zmod_p521_eq_of_mod_eq h
  linear_combination hz

private lemma p521_negY_eq (x y : ZMod p521_p) : p521_affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]
  have ha1 : p521_affCurve.a₁ = 0 := rfl
  have ha3 : p521_affCurve.a₃ = 0 := rfl
  rw [ha1, ha3]
  linear_combination

private lemma isMonoChain_encodeP521Point_hline (y : ZMod p521_p)
    (hns₀ : p521_affCurve.Nonsingular (p521HLineX0 : ZMod p521_p) y)
    (hns₁ : p521_affCurve.Nonsingular (p521HLineX1 : ZMod p521_p) y) :
    isMonoChain [encodeP521Point (.some (p521HLineX0 : ZMod p521_p) y hns₀),
                 encodeP521Point (.some (p521HLineX1 : ZMod p521_p) y hns₁)] := by
  obtain ⟨hx0_lt, hx1_lt, _, _, hmask, _, _⟩ := p521HLine_bounds_and_mask
  refine ⟨fun i => ?_, trivial⟩
  unfold encodeP521Point encodeAffinePoint
  dsimp only
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]; exact le_refl _
  · simp only [hi0, ↓reduceIte]
    by_cases hiw : i.val ≤ 521
    · simp only [hiw, ↓reduceIte, ZMod.val_natCast_of_lt hx0_lt, ZMod.val_natCast_of_lt hx1_lt]
      have hbit : p521HLineX0.testBit (i.val - 1) =
          (p521HLineX0.testBit (i.val - 1) && p521HLineX1.testBit (i.val - 1)) := by
        conv_lhs => rw [← hmask, Nat.testBit_and]
      revert hbit
      cases p521HLineX0.testBit (i.val - 1) <;> cases p521HLineX1.testBit (i.val - 1) <;> decide
    · simp only [hiw, ↓reduceIte]; exact le_refl _

private lemma p521_surjective_zmodSMul_nonzero (P : p521_affCurve.Point) (hP : P ≠ 0) :
    ∃ k : ZMod p521_n, k ≠ 0 ∧ zmodSMul p521_n k p521_G = P := by
  classical
  let f : ZMod p521_n → p521_affCurve.Point := fun k => zmodSMul p521_n k p521_G
  have hinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have hdiff : zmodSMul p521_n (a - b) p521_G = 0 := by
      rw [p521_zmodSMul_sub, hab, sub_self]
    unfold zmodSMul at hdiff
    have hdvd : p521_n ∣ (a - b).val := by
      have h0 := addOrderOf_dvd_of_nsmul_eq_zero hdiff
      rwa [p521_addOrderOf_G] at h0
    have hlt : (a - b).val < p521_n := (a - b).val_lt
    have h0 : (a - b).val = 0 := by
      rcases Nat.eq_zero_or_pos (a - b).val with h | hpos
      · exact h
      · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp h0)
  have hcard : Fintype.card (ZMod p521_n) = Fintype.card p521_affCurve.Point := by
    rw [ZMod.card, p521_fintype_card_eq_n]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
  obtain ⟨k, hk⟩ := hsurj P
  refine ⟨k, fun hk0 => hP ?_, hk⟩
  rw [← hk]; dsimp only [f]; rw [hk0, p521_zmodSMul_zero]

private lemma hasVecDrop_of_decodeNat_gt_46 {m r : ℕ} (F : (Fin m → Bool) → Fin r → Bool)
    (x y : Fin m → Bool) (hgt : decodeNat (F y) < decodeNat (F x)) :
    hasVecDrop F x y = true := by
  unfold hasVecDrop
  rw [List.any_eq_true]
  by_contra hno
  push Not at hno
  have hle : decodeNat (F x) ≤ decodeNat (F y) := by
    unfold decodeNat
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := hno j (List.mem_finRange j)
    cases hx : F x j <;> cases hy : F y j
    · exact le_refl _
    · exact Nat.zero_le _
    · simp [hx, hy] at hj
    · exact le_refl _
  omega

private lemma zmod_p521_n_neg_val_of_ne_zero {k : ZMod p521_n} (hk : k ≠ 0) :
    (-k).val = p521_n - k.val := by
  have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk ((ZMod.val_eq_zero k).mp h0)
  have hnk_pos : 0 < (-k).val := Nat.pos_of_ne_zero fun h0 => hnk ((ZMod.val_eq_zero (-k)).mp h0)
  have hk_lt : k.val < p521_n := k.val_lt
  have hnk_lt : (-k).val < p521_n := (-k).val_lt
  have hcast : ((k.val + (-k).val : ℕ) : ZMod p521_n) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  have hdvd : p521_n ∣ k.val + (-k).val := (ZMod.natCast_eq_zero_iff _ p521_n).mp hcast
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_contra hne1
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · rw [mul_zero] at hq; omega
    · have hq2 : 2 ≤ q := by omega
      have hge : p521_n * 2 ≤ p521_n * q := Nat.mul_le_mul_left p521_n hq2
      rw [← hq] at hge
      omega
  subst hq1; rw [mul_one] at hq; exact Nat.eq_sub_of_add_eq' hq

/-- **HEADLINE 46F — Valid-Curve-Point Horizontal-Line Monotone Markov `NOT`-Gate Lower Bound
(`1 ≤ notGateCount C`) on Canonical `NIST P-521` ECDLP (`SolvesP521CanonicalNonzero`):**
Along the explicit collinear horizontal-line valid curve points `P₀ = (2¹⁸, y₀) <_bit P₁ = (x₁, y₀)`
and their valid curve negatives `-P₀ = (2¹⁸, -y₀) <_bit -P₁ = (x₁, -y₀)` on literal `NIST P-521`,
one of the two valid-point monotone chains incurs a strict `521`-bit output vector drop, forcing
**`1 ≤ notGateCount C`** (zero `NOT` gates is impossible!) by Shield 41's multi-output Markov theorem! -/
theorem p521_canonicalNonzero_u2_notGateCount_ge_1 (C : BoolCircuit 1043 521)
    (hC : SolvesP521CanonicalNonzero C) :
    1 ≤ notGateCount C := by
  obtain ⟨hx0_lt, hx1_lt, _, hx_ne, _, hmod0, hmod1⟩ := p521HLine_bounds_and_mask
  have hns₀ := p521_affCurve_nonsingular_of_nat_mod hmod0
  have hns₁ := p521_affCurve_nonsingular_of_nat_mod hmod1
  let P₀ : p521_affCurve.Point := .some (p521HLineX0 : ZMod p521_p) (p521HLineY0 : ZMod p521_p) hns₀
  let P₁ : p521_affCurve.Point := .some (p521HLineX1 : ZMod p521_p) (p521HLineY0 : ZMod p521_p) hns₁
  have hP₀_ne0 : P₀ ≠ 0 := by intro h; dsimp only [P₀] at h; cases h
  have hP₁_ne0 : P₁ ≠ 0 := by intro h; dsimp only [P₁] at h; cases h
  have hP₀_ne_P₁ : P₀ ≠ P₁ := by
    intro heq
    have hx_eq : (p521HLineX0 : ZMod p521_p) = (p521HLineX1 : ZMod p521_p) := by
      dsimp only [P₀, P₁] at heq; injection heq
    have hv := congrArg ZMod.val hx_eq
    rw [ZMod.val_natCast_of_lt hx0_lt, ZMod.val_natCast_of_lt hx1_lt] at hv
    exact hx_ne hv
  obtain ⟨k₀, hk₀_ne0, hk₀_eq⟩ := p521_surjective_zmodSMul_nonzero P₀ hP₀_ne0
  obtain ⟨k₁, hk₁_ne0, hk₁_eq⟩ := p521_surjective_zmodSMul_nonzero P₁ hP₁_ne0
  have hk_ne : k₀ ≠ k₁ := fun h => hP₀_ne_P₁ (by rw [← hk₀_eq, ← hk₁_eq, h])
  have hval_ne : k₀.val ≠ k₁.val := fun h => hk_ne (by
    rw [← ZMod.natCast_zmod_val k₀, ← ZMod.natCast_zmod_val k₁, h])
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · -- `k₀.val < k₁.val` ⇒ `(-k₁).val = p521_n - k₁.val < p521_n - k₀.val = (-k₀).val`!
    have hns_neg₀ : p521_affCurve.Nonsingular (p521HLineX0 : ZMod p521_p) (-(p521HLineY0 : ZMod p521_p)) := by
      rw [← p521_negY_eq (p521HLineX0 : ZMod p521_p)]; exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hns₀
    have hns_neg₁ : p521_affCurve.Nonsingular (p521HLineX1 : ZMod p521_p) (-(p521HLineY0 : ZMod p521_p)) := by
      rw [← p521_negY_eq (p521HLineX1 : ZMod p521_p)]; exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hns₁
    have hnegP₀ : -P₀ = .some (p521HLineX0 : ZMod p521_p) (-(p521HLineY0 : ZMod p521_p)) hns_neg₀ := by
      dsimp only [P₀]; simp only [WeierstrassCurve.Affine.Point.neg_some, p521_negY_eq]
    have hnegP₁ : -P₁ = .some (p521HLineX1 : ZMod p521_p) (-(p521HLineY0 : ZMod p521_p)) hns_neg₁ := by
      dsimp only [P₁]; simp only [WeierstrassCurve.Affine.Point.neg_some, p521_negY_eq]
    have hmono : isMonoChain [encodeP521Point (-P₀), encodeP521Point (-P₁)] := by
      rw [hnegP₀, hnegP₁]
      exact isMonoChain_encodeP521Point_hline _ hns_neg₀ hns_neg₁
    have hsm₀ : zmodSMul p521_n (-k₀) p521_G = -P₀ := by rw [p521_zmodSMul_neg, hk₀_eq]
    have hsm₁ : zmodSMul p521_n (-k₁) p521_G = -P₁ := by rw [p521_zmodSMul_neg, hk₁_eq]
    have hd₀ : decodeNat (evalBool C (encodeP521Point (-P₀))) = p521_n - k₀.val := by
      rw [← hsm₀, hC (-k₀) (neg_ne_zero.mpr hk₀_ne0), zmod_p521_n_neg_val_of_ne_zero hk₀_ne0]
    have hd₁ : decodeNat (evalBool C (encodeP521Point (-P₁))) = p521_n - k₁.val := by
      rw [← hsm₁, hC (-k₁) (neg_ne_zero.mpr hk₁_ne0), zmod_p521_n_neg_val_of_ne_zero hk₁_ne0]
    have hk₁_lt_n : k₁.val < p521_n := k₁.val_lt
    have hdrop : hasVecDrop (evalBool C) (encodeP521Point (-P₀)) (encodeP521Point (-P₁)) = true :=
      hasVecDrop_of_decodeNat_gt_46 (evalBool C) _ _ (by rw [hd₀, hd₁]; omega)
    have hmk := markov_vecDrops_le_two_pow_notGateCount C (evalBool C)
      [encodeP521Point (-P₀), encodeP521Point (-P₁)] hmono (fun _ _ => rfl)
    simp only [countVecDrops, hdrop, ↓reduceIte] at hmk
    by_contra h0
    have hr0 : notGateCount C = 0 := by omega
    rw [hr0] at hmk; omega
  · -- `k₁.val < k₀.val` ⇒ direct drop on `[encodeP521Point P₀, encodeP521Point P₁]`!
    have hmono : isMonoChain [encodeP521Point P₀, encodeP521Point P₁] :=
      isMonoChain_encodeP521Point_hline _ hns₀ hns₁
    have hd₀ : decodeNat (evalBool C (encodeP521Point P₀)) = k₀.val := by
      rw [← hk₀_eq, hC k₀ hk₀_ne0]
    have hd₁ : decodeNat (evalBool C (encodeP521Point P₁)) = k₁.val := by
      rw [← hk₁_eq, hC k₁ hk₁_ne0]
    have hdrop : hasVecDrop (evalBool C) (encodeP521Point P₀) (encodeP521Point P₁) = true :=
      hasVecDrop_of_decodeNat_gt_46 (evalBool C) _ _ (by rw [hd₀, hd₁]; exact hgt)
    have hmk := markov_vecDrops_le_two_pow_notGateCount C (evalBool C)
      [encodeP521Point P₀, encodeP521Point P₁] hmono (fun _ _ => rfl)
    simp only [countVecDrops, hdrop, ↓reduceIte] at hmk
    by_contra h0
    have hr0 : notGateCount C = 0 := by omega
    rw [hr0] at hmk; omega

theorem p521_canonical_u2_notGateCount_ge_1 (C : BoolCircuit 1043 521)
    (hC : SolvesP521Canonical C) :
    1 ≤ notGateCount C :=
  p521_canonicalNonzero_u2_notGateCount_ge_1 C hC.toNonzero

/-- **HEADLINE 46G — Raw `Cslib` `U₂` Multi-Output `NIST P-521` ECDLP Size Breakthrough
(`1,565 ≤ C.size`, Strictly Past Shield 43's `1,564`!):**
Stacks Shield 43's `1,564 ≤ binaryGateCount C` (`p521_exactNonzero_u2_binaryGateCount_ge_1564`)
with our horizontal-line valid-curve-point monotone Markov bound `1 ≤ notGateCount C` via
`binaryGateCount_add_notGateCount_le_size`! -/
theorem p521_canonicalNonzero_u2_size_ge_1565 (C : BoolCircuit 1043 521)
    (hC : SolvesP521CanonicalNonzero C) :
    1565 ≤ C.size := by
  have hbin : 1564 ≤ binaryGateCount C :=
    p521_exactNonzero_u2_binaryGateCount_ge_1564 C hC.toExactNonzero
  have hnot : 1 ≤ notGateCount C :=
    p521_canonicalNonzero_u2_notGateCount_ge_1 C hC
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

theorem p521_canonical_u2_size_ge_1565 (C : BoolCircuit 1043 521)
    (hC : SolvesP521Canonical C) :
    1565 ≤ C.size :=
  p521_canonicalNonzero_u2_size_ge_1565 C hC.toNonzero

/-! ### 3.2 Unrestricted Full-16-Gate `B₂` `519 ≤ C.nonlinearGateCount` & `1,041 ≤ C.size` on `SolvesP521ExactB2` -/

/-- No 2-torsion on literal `NIST P-521` (`#E(𝔽_p) = p521_n` is an odd prime, so `y ≠ 0` on every
affine curve point `(x, y)`!). -/
private lemma p521_affPoint_y_ne_zero {x y : ZMod p521_p}
    (hns : p521_affCurve.Nonsingular x y) : y ≠ 0 := by
  intro hy0
  subst hy0
  let P : p521_affCurve.Point := .some x 0 hns
  have hP_ne : P ≠ 0 := by intro h; dsimp only [P] at h; cases h
  have hneg : -P = P := by
    dsimp only [P]
    simp only [WeierstrassCurve.Affine.Point.neg_some, p521_negY_eq, neg_zero]
  have h2P : (2 : ℕ) • P = 0 := by
    rw [two_nsmul]; calc P + P = P + -P := by rw [hneg]
      _ = 0 := add_neg_cancel P
  have hdvd2 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2P
  have hord2 : addOrderOf P = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exfalso
      have h1P : (1 : ℕ) • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
      simp only [one_nsmul] at h1P
      exact hP_ne h1P
    · exact h2
  have hdvd_card : addOrderOf P ∣ Fintype.card p521_affCurve.Point :=
    addOrderOf_dvd_card (x := P)
  rw [hord2, p521_fintype_card_eq_n] at hdvd_card
  have hodd : p521_n % 2 = 1 := by decide
  omega

/-- Subtracting `m < 2^w` from the Mersenne all-ones integer `2^w - 1` complements every bit `b < w`! -/
private lemma nat_mersenne_sub_testBit :
    ∀ (w m b : ℕ), m < 2 ^ w → b < w → ((2 ^ w - 1) - m).testBit b = !(m.testBit b)
  | 0, _, _, _, hb => by omega
  | w + 1, m, b, hm, hb => by
      have hpow_pos : 0 < 2 ^ w := Nat.two_pow_pos w
      have hpow : 2 ^ (w + 1) - 1 = 1 + 2 * (2 ^ w - 1) := by rw [pow_succ']; omega
      have hm_div : m / 2 < 2 ^ w := by rw [pow_succ'] at hm; omega
      have hsub : (2 ^ (w + 1) - 1) - m = (1 - m % 2) + 2 * ((2 ^ w - 1) - m / 2) := by omega
      cases b with
      | zero =>
          rw [hsub, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mul_mod_self_left]
          have hmod2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
          rcases hmod2 with h0 | h1
          · simp [h0]
          · simp [h1]
      | succ b' =>
          rw [hsub, Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : ((1 - m % 2) + 2 * ((2 ^ w - 1) - m / 2)) / 2 = (2 ^ w - 1) - m / 2 := by
            omega
          rw [hdiv]
          exact nat_mersenne_sub_testBit w (m / 2) b' hm_div (by omega)

private lemma zmod_p521_p_neg_val_of_ne_zero {y : ZMod p521_p} (hy : y ≠ 0) :
    (-y).val = p521_p - y.val := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h0 => hy ((ZMod.val_eq_zero y).mp h0)
  have hny_pos : 0 < (-y).val := Nat.pos_of_ne_zero fun h0 => hny ((ZMod.val_eq_zero (-y)).mp h0)
  have hy_lt : y.val < p521_p := y.val_lt
  have hny_lt : (-y).val < p521_p := (-y).val_lt
  have hcast : ((y.val + (-y).val : ℕ) : ZMod p521_p) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
  have hdvd : p521_p ∣ y.val + (-y).val := (ZMod.natCast_eq_zero_iff _ p521_p).mp hcast
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_contra hne1
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · rw [mul_zero] at hq; omega
    · have hq2 : 2 ≤ q := by omega
      have hge : p521_p * 2 ≤ p521_p * q := Nat.mul_le_mul_left p521_p hq2
      rw [← hq] at hge
      omega
  subst hq1; rw [mul_one] at hq; exact Nat.eq_sub_of_add_eq' hq

private lemma p521_zmodSMul_ne_zero_of_ne_zero {k : ZMod p521_n} (hk : k ≠ 0) :
    zmodSMul p521_n k p521_G ≠ 0 := by
  intro h0
  unfold zmodSMul at h0
  have hdvd0 := addOrderOf_dvd_of_nsmul_eq_zero h0
  rw [p521_addOrderOf_G] at hdvd0
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun hz => hk ((ZMod.val_eq_zero k).mp hz)
  have hk_lt : k.val < p521_n := k.val_lt
  have hle := Nat.le_of_dvd hk_pos hdvd0
  omega

/-- **Mersenne-Prime Coordinate Cancellation Identity on `NIST P-521` (`p521_p = 2^521 - 1`):**
For EVERY nonzero scalar `k : ZMod p521_n`, adding `encodeP521Point(k • G)` and
`encodeP521Point((-k) • G)` over `ZMod 2` cancels EVERY `x`-coordinate bit to `0` and EVERY
`y`-coordinate bit to `1` (a constant independent of `k`!)! -/
private lemma encodeP521Point_neg_b2z_add {k : ZMod p521_n} (hk : k ≠ 0) (a : Fin 1043) :
    b2z (encodeP521Point (zmodSMul p521_n k p521_G) a) +
      b2z (encodeP521Point (zmodSMul p521_n (-k) p521_G) a) =
      if 521 < a.val then (1 : ZMod 2) else 0 := by
  rw [p521_zmodSMul_neg]
  have hP_ne0 := p521_zmodSMul_ne_zero_of_ne_zero hk
  cases hP : zmodSMul p521_n k p521_G with
  | zero => exact absurd hP hP_ne0
  | some x y hns =>
      have hy_ne0 : y ≠ 0 := p521_affPoint_y_ne_zero hns
      have hns_neg : p521_affCurve.Nonsingular x (-y) := by
        rw [← p521_negY_eq x y]; exact (WeierstrassCurve.Affine.nonsingular_neg x y).mpr hns
      have hneg_eq : -(WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some x (-y) hns_neg := by
        simp only [WeierstrassCurve.Affine.Point.neg_some, p521_negY_eq]
      rw [hneg_eq]
      unfold encodeP521Point encodeAffinePoint
      dsimp only
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte]; decide
      · simp only [ha0, ↓reduceIte]
        by_cases haw : a.val ≤ 521
        · have hnot521 : ¬ (521 < a.val) := by omega
          simp only [haw, hnot521, ↓reduceIte]
          cases x.val.testBit (a.val - 1) <;> decide
        · have h521 : 521 < a.val := by omega
          simp only [haw, h521, ↓reduceIte]
          have hny_val : (-y).val = (2 ^ 521 - 1) - y.val := by
            rw [zmod_p521_p_neg_val_of_ne_zero hy_ne0]; rfl
          have hy_lt : y.val < 2 ^ 521 := lt_trans y.val_lt p521_p_lt_two_pow_521
          rw [hny_val, nat_mersenne_sub_testBit 521 y.val (a.val - 1 - 521) hy_lt (by omega)]
          cases y.val.testBit (a.val - 1 - 521) <;> decide

private theorem nonAndType_b2op_is_affine_46 {op : B2Op} (h : isAndTypeB2Op op = false) :
    ∃ c d₁ d₂ : ZMod 2, ∀ a b : Bool, b2z (op a b) = c + d₁ * b2z a + d₂ * b2z b := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp only [h00, h01, h10, h11] at h
  · exact ⟨0, 0, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · cases h
  · exact ⟨0, 1, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · exact ⟨0, 0, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · exact ⟨0, 1, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · cases h
  · exact ⟨1, 1, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · exact ⟨1, 0, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · exact ⟨1, 1, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · cases h
  · exact ⟨1, 0, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩

private theorem b2_trace_in_affine_add_nonlinear_span_46 {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g),
      ∃ (c : ZMod 2) (α : Fin n → ZMod 2) (β : P.nonlinearGates → ZMod 2),
        ∀ xb : Fin n → Bool,
          b2z (P.trace xb w) =
            c + (∑ a : Fin n, α a * b2z (xb a)) +
              ∑ u : P.nonlinearGates, β u * b2z (P.eval xb u.1)
  | 0, .empty, .input a =>
      ⟨0, fun a' => if a' = a then 1 else 0, fun u => Fin.elim0 u.1, fun xb => by
        simp [B2Program.trace]⟩
  | 0, .empty, .gate u => Fin.elim0 u
  | g + 1, .gate prev line, w => by
      have liftSpan : ∀ (w' : B2Wire n g),
          ∃ (c : ZMod 2) (α : Fin n → ZMod 2) (β : (prev.gate line).nonlinearGates → ZMod 2),
            ∀ xb : Fin n → Bool,
              b2z (prev.trace xb w') =
                c + (∑ a : Fin n, α a * b2z (xb a)) +
                  ∑ u : (prev.gate line).nonlinearGates, β u * b2z ((prev.gate line).eval xb u.1) := by
        intro w'
        obtain ⟨c, α, β, hsp⟩ := b2_trace_in_affine_add_nonlinear_span_46 prev w'
        let βf : Fin (g + 1) → ZMod 2 :=
          Fin.lastCases 0 (fun u' =>
            if hu' : u' ∈ prev.nonlinearGates then β ⟨u', hu'⟩ else 0)
        refine ⟨c, α, fun u => βf u.1, fun xb => ?_⟩
        rw [hsp xb]
        congr 1
        have hnl := prev.nonlinearGates_gate line
        have hsum_eq : (∑ u : (prev.gate line).nonlinearGates,
            βf u.1 * b2z ((prev.gate line).eval xb u.1)) =
            ∑ u ∈ (prev.gate line).nonlinearGates,
              βf u * b2z ((prev.gate line).eval xb u) :=
          Finset.sum_coe_sort (prev.gate line).nonlinearGates
            (fun u => βf u * b2z ((prev.gate line).eval xb u))
        rw [hsum_eq, hnl]
        cases hand : isAndTypeB2Op line.op
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_map, Fin.coe_castSuccEmb,
            βf, Fin.lastCases_castSucc, B2Program.eval_gate_castSucc]
          rw [← Finset.sum_coe_sort prev.nonlinearGates]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [u.2]
        · simp only [↓reduceIte]
          have hnot : Fin.last g ∉ prev.nonlinearGates.map Fin.castSuccEmb := by
            intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩
            exact Fin.castSucc_ne_last v hv
          rw [Finset.sum_insert hnot, Finset.sum_map]
          simp only [βf, Fin.lastCases_last, zero_mul, zero_add,
            Fin.coe_castSuccEmb, Fin.lastCases_castSucc, B2Program.eval_gate_castSucc]
          rw [← Finset.sum_coe_sort prev.nonlinearGates]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [u.2]
      cases w with
      | input a =>
          simpa [B2Program.trace] using liftSpan (.input a)
      | gate u =>
          cases u using Fin.lastCases with
          | cast u' =>
              simpa [B2Program.trace, B2Program.eval_gate_castSucc] using liftSpan (.gate u')
          | last =>
              cases hand : isAndTypeB2Op line.op
              · obtain ⟨c₀, d₁, d₂, hop⟩ := nonAndType_b2op_is_affine_46 hand
                obtain ⟨c₁, α₁, β₁, h₁⟩ := liftSpan line.left
                obtain ⟨c₂, α₂, β₂, h₂⟩ := liftSpan line.right
                refine ⟨c₀ + d₁ * c₁ + d₂ * c₂,
                  fun a => d₁ * α₁ a + d₂ * α₂ a,
                  fun v => d₁ * β₁ v + d₂ * β₂ v, fun xb => ?_⟩
                rw [B2Program.trace_gate, B2Program.eval_gate_last, hop, h₁ xb, h₂ xb]
                simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
                ring
              · have hmem : Fin.last g ∈ (prev.gate line).nonlinearGates := by
                  rw [prev.nonlinearGates_gate, hand]; simp
                refine ⟨0, fun _ => 0,
                  fun v => if v = ⟨Fin.last g, hmem⟩ then 1 else 0, fun xb => ?_⟩
                simp [B2Program.trace]

private theorem exact_b2_eval_at_unique_46 (C : B2Circuit 1043 521) (hC : SolvesP521ExactB2 C)
    {k : ℕ} (hlo : 2 ^ 521 - p521_n ≤ k) (hhi : k < p521_n) (j : Fin 521) :
    C.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) j = k.testBit j.val := by
  have hsol := hC (k : ZMod p521_n)
  unfold solvesP521AtB2 at hsol
  set d := decodeNat (C.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)))
  have hd_lt : d < 2 ^ 521 := decodeNat_lt_p6 _
  have hmod : d % p521_n = k := by
    have hv := congrArg ZMod.val hsol
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hhi] at hv
    exact hv
  have hn_big : 2 ^ 521 < p521_n * 2 := by decide
  have hd_eq : d = k := by
    have hdiv := Nat.div_add_mod d p521_n
    rw [hmod] at hdiv
    have hq : d / p521_n < 2 := Nat.div_lt_of_lt_mul (lt_trans hd_lt hn_big)
    interval_cases (d / p521_n) <;> omega
  have hbits : C.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) = encodeNat 521 k := by
    have he := encodeNat_decodeNat_p6 (C.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)))
    change encodeNat 521 d = _ at he
    rw [hd_eq] at he
    exact he.symm
  rw [hbits]; rfl

private theorem zmod_p521_ne_zero_of_unique_range_46 {k : ℕ}
    (hlo : 2 ^ 521 - p521_n ≤ k) (hhi : k < p521_n) :
    (k : ZMod p521_n) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hhi, ZMod.val_zero] at hv
  have hpos : 0 < 2 ^ 521 - p521_n := by decide
  omega

private def kAWitness46 (j : ℕ) : ℕ :=
  let base := if j == 520 then 0 else 1 <<< 520
  if p521_n.testBit (j - 1) then base + ((1 <<< (j - 1)) - 1) else base

private def kBWitness46 (j : ℕ) : ℕ :=
  kAWitness46 j + (1 <<< (j - 1))

private def checkOneMersenne46 (j : ℕ) : Bool :=
  let kA := kAWitness46 j
  let kB := kBWitness46 j
  let nkA := Nat.sub p521_n kA
  let nkB := Nat.sub p521_n kB
  let d := Nat.sub (1 <<< 521) p521_n
  let fA := Nat.xor kA nkA
  let fB := Nat.xor kB nkB
  let diff := Nat.xor fA fB
  decide (d ≤ kA) && decide (kA < p521_n) && decide (d ≤ nkA) && decide (nkA < p521_n) &&
  decide (d ≤ kB) && decide (kB < p521_n) && decide (d ≤ nkB) && decide (nkB < p521_n) &&
  decide (Nat.land diff (Nat.sub (1 <<< j) 1) = 0) && diff.testBit j

private def checkAllMersenne519_46 : List ℕ → Bool
  | [] => true
  | j :: rest => checkOneMersenne46 j && checkAllMersenne519_46 rest

private lemma allMersenne519_ok_46 :
    checkAllMersenne519_46 ((List.range 519).map (· + 2)) = true := by
  decide

private lemma checkAllMersenne519_mem_46 :
    ∀ (L : List ℕ), checkAllMersenne519_46 L = true → ∀ j ∈ L, checkOneMersenne46 j = true
  | [], _, _, hj => by simp at hj
  | x :: rest, h, j, hj => by
      unfold checkAllMersenne519_46 at h; simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact h.1
      · exact checkAllMersenne519_mem_46 rest h.2 j hmem

private lemma checkOneMersenne46_of_range {j : ℕ} (hlo : 2 ≤ j) (hhi : j < 521) :
    checkOneMersenne46 j = true := by
  refine checkAllMersenne519_mem_46 _ allMersenne519_ok_46 j ?_
  rw [List.mem_map]
  exact ⟨j - 2, List.mem_range.mpr (by omega), by omega⟩

private lemma zmod2_add_self_46 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma b2z_xor_46 (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private lemma zmod2_eq_one_of_ne_zero_46 {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

/-- **HEADLINE 46H — Unrestricted Full-`B₂` Multiplicative Complexity Floor on Literal
`NIST P-521` ECDLP (`519 ≤ C.nonlinearGateCount` on `SolvesP521ExactB2`):**
Proved with **ZERO large matrices** by combining Mersenne-prime negation cancellation
(`p521_p = 2^521 - 1`, `y ≠ 0` by odd prime curve order `p521_n`, so `encodeP521Point(k G) +
encodeP521Point((-k) G)` over `GF(2)` is constant across all `k ≠ 0`!) with our closed-form
`519`-coordinate borrow witness `(kAWitness46 j, kBWitness46 j)` for `2 ≤ j ≤ 520`! -/
theorem p521_exact_b2_nonlinear_ge_519 (C : B2Circuit 1043 521) (hC : SolvesP521ExactB2 C) :
    519 ≤ C.nonlinearGateCount := by
  classical
  have hex : ∀ j : Fin 521, ∃ (c : ZMod 2) (α : Fin 1043 → ZMod 2)
      (β : C.program.nonlinearGates → ZMod 2),
      ∀ xb : Fin 1043 → Bool,
        b2z (C.eval xb j) =
          c + (∑ a : Fin 1043, α a * b2z (xb a)) +
            ∑ u : C.program.nonlinearGates, β u * b2z (C.program.eval xb u.1) :=
    fun j => b2_trace_in_affine_add_nonlinear_span_46 C.program (C.outputs j)
  choose c α β hspan using hex
  let emb519 : (Fin 519 → ZMod 2) → (Fin 521 → ZMod 2) := fun v j =>
    if h : 2 ≤ j.val then v ⟨j.val - 2, by omega⟩ else 0
  let B519 : (Fin 519 → ZMod 2) → (C.program.nonlinearGates → ZMod 2) := fun v u =>
    ∑ j : Fin 521, emb519 v j * β j u
  have hB519_inj : Function.Injective B519 := by
    intro v₁ v₂ hBeq
    by_contra hv_ne
    have hex_i : ∃ i : Fin 519, v₁ i ≠ v₂ i := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let w : Fin 521 → ZMod 2 := fun j => emb519 v₁ j + emb519 v₂ j
    have hw_ker : ∀ u : C.program.nonlinearGates, (∑ j : Fin 521, w j * β j u) = 0 := by
      intro u
      have hu := congrFun hBeq u
      dsimp only [B519] at hu
      simp_rw [w, add_mul]
      rw [Finset.sum_add_distrib, hu, zmod2_add_self_46]
    have hw_comb : ∀ xb : Fin 1043 → Bool,
        (∑ j : Fin 521, w j * b2z (C.eval xb j)) =
          (∑ j : Fin 521, w j * c j) +
            ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * b2z (xb a) := by
      intro xb
      have h1 : ∀ j : Fin 521, w j * b2z (C.eval xb j) =
          w j * c j + (∑ a : Fin 1043, (w j * α j a) * b2z (xb a)) +
            ∑ u : C.program.nonlinearGates, (w j * β j u) * b2z (C.program.eval xb u.1) := by
        intro j
        rw [hspan j xb, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        simp_rw [mul_assoc]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hnl0 : (∑ x : Fin 521, ∑ u : C.program.nonlinearGates,
          (w x * β x u) * b2z (C.program.eval xb u.1)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [← Finset.sum_mul, hw_ker u, zero_mul]
      rw [hnl0, add_zero]
      have hswap : (∑ x : Fin 521, ∑ a : Fin 1043, (w x * α x a) * b2z (xb a)) =
          ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * b2z (xb a) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
      rw [hswap]
    -- On ANY scalar `k` with `2^521 - p521_n ≤ k < p521_n` and `2^521 - p521_n ≤ p521_n - k < p521_n`,
    -- summing `hw_comb` at `k • G` and `(-k) • G` equals the `k`-independent constant `C_odd`!
    let C_odd : ZMod 2 := ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * (if 521 < a.val then 1 else 0)
    have hpair_const : ∀ k : ℕ,
        2 ^ 521 - p521_n ≤ k → k < p521_n →
        2 ^ 521 - p521_n ≤ p521_n - k → p521_n - k < p521_n →
        (∑ j : Fin 521, w j * b2z ((Nat.xor k (p521_n - k)).testBit j.val)) = C_odd := by
      intro k hk_lo hk_hi hnk_lo hnk_hi
      have hk_nz := zmod_p521_ne_zero_of_unique_range_46 hk_lo hk_hi
      have hneg_cast : (((p521_n - k : ℕ) : ZMod p521_n)) = -(k : ZMod p521_n) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hk_hi), ZMod.natCast_self]
      set xb₁ := encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)
      set xb₂ := encodeP521Point (zmodSMul p521_n (((p521_n - k : ℕ) : ZMod p521_n)) p521_G)
      have hlhs : (∑ j : Fin 521, w j * b2z ((Nat.xor k (p521_n - k)).testBit j.val)) =
          (∑ j : Fin 521, w j * b2z (C.eval xb₁ j)) + (∑ j : Fin 521, w j * b2z (C.eval xb₂ j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, exact_b2_eval_at_unique_46 C hC hk_lo hk_hi j,
            exact_b2_eval_at_unique_46 C hC hnk_lo hnk_hi j]
        change w j * b2z ((k ^^^ (p521_n - k)).testBit j.val) = _
        rw [Nat.testBit_xor, b2z_xor_46]
      rw [hlhs, hw_comb xb₁, hw_comb xb₂]
      have hcancel_c : ((∑ j : Fin 521, w j * c j) + ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * b2z (xb₁ a)) +
          ((∑ j : Fin 521, w j * c j) + ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * b2z (xb₂ a)) =
          (∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * (b2z (xb₁ a) + b2z (xb₂ a))) := by
        set C₀ := ∑ j : Fin 521, w j * c j
        set S₁ := ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * b2z (xb₁ a)
        set S₂ := ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * b2z (xb₂ a)
        calc (C₀ + S₁) + (C₀ + S₂) = (C₀ + C₀) + (S₁ + S₂) := by ring
          _ = S₁ + S₂ := by rw [zmod2_add_self_46, zero_add]
          _ = ∑ a : Fin 1043, (∑ j : Fin 521, w j * α j a) * (b2z (xb₁ a) + b2z (xb₂ a)) := by
                dsimp only [S₁, S₂]; rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun a _ => (mul_add _ _ _).symm
      rw [hcancel_c]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hxb2 : xb₂ a = encodeP521Point (zmodSMul p521_n (-(k : ZMod p521_n)) p521_G) a := by
        dsimp only [xb₂]; rw [hneg_cast]
      rw [hxb2, encodeP521Point_neg_b2z_add hk_nz a]
    -- Find the MAXIMUM index `j_max ∈ Fin 521` with `w j_max ≠ 0` (`2 ≤ j_max.val`!):
    let Sw : Finset (Fin 521) := Finset.univ.filter fun j => w j ≠ 0
    have hj₀_mem : (⟨i₀.val + 2, by omega⟩ : Fin 521) ∈ Sw := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [w, emb519]
      have h2 : 2 ≤ (⟨i₀.val + 2, by omega⟩ : Fin 521).val := by dsimp; omega
      simp only [h2, ↓reduceDIte]
      have hidx : (⟨i₀.val + 2 - 2, by omega⟩ : Fin 519) = i₀ := Fin.ext (by dsimp; omega)
      rw [hidx]
      intro h0
      apply hi₀
      have h1 : v₁ i₀ + v₂ i₀ + v₂ i₀ = 0 + v₂ i₀ := congrArg (· + v₂ i₀) h0
      rw [add_assoc, zmod2_add_self_46, add_zero, zero_add] at h1
      exact h1
    let j_max : Fin 521 := Sw.max' ⟨_, hj₀_mem⟩
    have hjmax_mem : j_max ∈ Sw := Finset.max'_mem Sw ⟨_, hj₀_mem⟩
    have hjmax_ge2 : 2 ≤ j_max.val := by
      have hle : (⟨i₀.val + 2, by omega⟩ : Fin 521) ≤ j_max := Finset.le_max' Sw _ hj₀_mem
      change i₀.val + 2 ≤ j_max.val at hle; omega
    have hw_jmax : w j_max = 1 := zmod2_eq_one_of_ne_zero_46 (Finset.mem_filter.mp hjmax_mem).2
    have hw_gt : ∀ j : Fin 521, j_max.val < j.val → w j = 0 := by
      intro j hgt
      by_contra hnz
      have hle : j ≤ j_max := Finset.le_max' Sw j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      change j.val ≤ j_max.val at hle; omega
    -- Apply `checkOneMersenne46 j_max.val = true`!
    have hchk := checkOneMersenne46_of_range hjmax_ge2 j_max.isLt
    unfold checkOneMersenne46 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hkA_lo, hkA_hi⟩, hnkA_lo⟩, hnkA_hi⟩, hkB_lo⟩, hkB_hi⟩, hnkB_lo⟩, hnkB_hi⟩, hlow0⟩, hbit_j⟩
    have hsh521 : (1 <<< 521) = 2 ^ 521 := by rw [Nat.shiftLeft_eq, one_mul]
    change (1 <<< 521) - p521_n ≤ kAWitness46 j_max.val at hkA_lo
    change (1 <<< 521) - p521_n ≤ p521_n - kAWitness46 j_max.val at hnkA_lo
    change p521_n - kAWitness46 j_max.val < p521_n at hnkA_hi
    change (1 <<< 521) - p521_n ≤ kBWitness46 j_max.val at hkB_lo
    change (1 <<< 521) - p521_n ≤ p521_n - kBWitness46 j_max.val at hnkB_lo
    change p521_n - kBWitness46 j_max.val < p521_n at hnkB_hi
    rw [hsh521] at hkA_lo hnkA_lo hkB_lo hnkB_lo
    have heqA := hpair_const (kAWitness46 j_max.val) hkA_lo hkA_hi hnkA_lo hnkA_hi
    have heqB := hpair_const (kBWitness46 j_max.val) hkB_lo hkB_hi hnkB_lo hnkB_hi
    have hsum0 : (∑ j : Fin 521, w j *
        (b2z ((Nat.xor (kAWitness46 j_max.val) (p521_n - kAWitness46 j_max.val)).testBit j.val) +
         b2z ((Nat.xor (kBWitness46 j_max.val) (p521_n - kBWitness46 j_max.val)).testBit j.val))) = 0 := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, heqA, heqB, zmod2_add_self_46]
    set fA := Nat.xor (kAWitness46 j_max.val) (p521_n - kAWitness46 j_max.val)
    set fB := Nat.xor (kBWitness46 j_max.val) (p521_n - kBWitness46 j_max.val)
    change Nat.land (Nat.xor fA fB) (Nat.sub (1 <<< j_max.val) 1) = 0 at hlow0
    change (Nat.xor fA fB).testBit j_max.val = true at hbit_j
    have hlow_zero : ∀ j : Fin 521, j.val < j_max.val →
        b2z (fA.testBit j.val) + b2z (fB.testBit j.val) = 0 := by
      intro j hjlt
      have hand0 : (Nat.land (Nat.xor fA fB) (Nat.sub (1 <<< j_max.val) 1)).testBit j.val = false := by
        rw [hlow0]; exact Nat.zero_testBit j.val
      change ((fA ^^^ fB) &&& (1 <<< j_max.val - 1)).testBit j.val = false at hand0
      have hshj : 1 <<< j_max.val = 2 ^ j_max.val := by rw [Nat.shiftLeft_eq, one_mul]
      have hones : (2 ^ j_max.val - 1).testBit j.val = true := by
        simpa using nat_mersenne_sub_testBit j_max.val 0 j.val (Nat.two_pow_pos _) hjlt
      rw [Nat.testBit_and, Nat.testBit_xor, hshj, hones, Bool.and_true] at hand0
      rw [← b2z_xor_46, hand0]; rfl
    have hsum1 : (∑ j : Fin 521, w j * (b2z (fA.testBit j.val) + b2z (fB.testBit j.val))) = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j_max)]
      have hrest0 : (∑ j ∈ Finset.univ.erase j_max,
          w j * (b2z (fA.testBit j.val) + b2z (fB.testBit j.val))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjne : j.val ≠ j_max.val := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · rw [hlow_zero j hlt, mul_zero]
        · rw [hw_gt j hgt, zero_mul]
      rw [hrest0, add_zero, hw_jmax, one_mul, ← b2z_xor_46, ← Nat.testBit_xor]
      change (fA ^^^ fB).testBit j_max.val = true at hbit_j
      rw [hbit_j]; rfl
    rw [hsum1] at hsum0
    exact one_ne_zero hsum0
  have hcard := Fintype.card_le_of_injective B519 hB519_inj
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-! #### 30-Point Difference-Mask Certificate (`p521_exact_no_pair_xor_coord2_nonzero`) -/

private def k0Scalar46 : ℕ := p521_n - (1 <<< 30)

private def p521Pows31 : List (ℕ × ℕ) := [
  (0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66, 0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650),
  (0x433c219024277e7e682fcb288148c282747403279b1ccc06352c6e5505d769be97b3b204da6ef55507aa104a3a35c5af41cf2fa364d60fd967f43e3933ba6d783d, 0xf4bb8cc7f86db26700a7f3eceeeed3f0b5c6b5107c4da97740ab21a29906c42dbbb3e377de9f251f6b93937fa99a3248f4eafcbe95edc0f4f71be356d661f41b02),
  (0x35b5df64ae2ac204c354b483487c9070cdc61c891c5ff39afc06c5d55541d3ceac8659e24afe3d0750e8b88e9f078af066a1d5025b08e5a5e2fbc87412871902f3, 0x82096f84261279d2b673e0178eb0b4abb65521aef6e6e32e1b5ae63fe2f19907f279f283e54ba385405224f750a95b85eebb7faef04699d1d9e21f47fc346e4d0d),
  (0x822c40fb6301f7262a8348396b010e25bd4e29d8a9b003e0a8b8a3b05f826298f5bfea5b8579f49f08b598c1bc8d79e1ab56289b5a6f4040586f9ea54aa78ce68, 0x16331911d5542fc482048fdab6e78853b9a44f8ede9e2c0715b5083de610677a8f189e9c0aa5911b4bff0ba0df065c578699f3ba940094713538ad642f11f17801c),
  (0x1d17d10d8a89c8ad05dda97da26ac743b0b2a87f66192fd3f3dd632f8d20b188a52943ff18861ca00a0e5965da7985630df0dbf5c8007dcdc533a6c508f81a8402f, 0x7a37343c582d77001fc714b18d3d3e69721335e4c3b800d50ec7ca30c94b6b82c1c182e1398db547aa0b3075ac9d9988529e3004d28d18633352e272f89bc73abe),
  (0x166ba3596d20a3a469443707af94ba15b343e3e16654e068038dba7ecefb9e5ebd6ea04a35dc73596ec67d69bd6ba5d1f949cf7475cd6c5c78247915ab876e56a9e, 0x477b0ff4d1940ab8111635e75ff3e08268ff7bd8bf5ff01967c1df01c65c2dd77de204cdb818cdd6b9b74de1c7ea0f36dfcd98c965ab96163695ca9a9914a156aa),
  (0x1ab9aa17dce1112ecd14f3d7c0392fec2a67ebdbba81860bbacb614b9ccf8872d271bebd3c5efda3773a7c02c1603e7001df5aab8029a04fd41b53dc38ce320f742, 0x748d70eb848e920573aa10217c57b9586d9bb1cc8b2fb1dc1d0c63ba369e87ab8bac165ba1508d4b10f4a7b9e3af958043c1c1a5dba0653dd45af17058a5f8df5b),
  (0x17cd41259f27e381f83631c070153023fa83c9698bbc2d6dd2cd3124af75ce07d974e49496876271d7d51df70816a5f814f2e27e720e23413b576b026e5736fa9e0, 0x6f6e5df506a8283dce5330ffdefbc7a682dce01ed3e7df79661b4fabc3b1af9ca9a49ff4b0dc99ac8c4e69c32464ace6130e3434093472a8e4bc309412c9dfb131),
  (0x1d5f40a0f02b5ac20c9458afc780f312e9903c7389ecb5b47a9b85fa9e8f269cb337b8f4f6e8c2a465a9c9152c41f5d4723e46b33cb95e50b81b38e8b9069be00ac, 0x8e3503aa73413c42fc981bba93103b69c540ed2a81e5b45635062dc3aa57354f17965cf65738e3bceb58d2b99dbd29a67b1430cd504d4a77848fac1245486bde7f),
  (0xe5a81286a6d64d3185e82c7e7d429af87007c068dd0db7f48b03311c98360fdf80b9047fc044463c8d8264f7ff0ea4f3c4e1485e3636c0850a48e3c3a9bd47f93, 0x137dcfc7192ced85f267999170f1b15ad2227764de20a51c0ac96db5ced9fc99e2c2aeac3b0e2dec0b50d8eee9a08c607d57c54b93f58a5e905e1d75c7eef97408e),
  (0x18c4bfffdbead5fad3bfd6eee9fc57a09d0617a16b820ae9103fe5a47af97fbdb12ba941fa43663525b3e45f2e50f48c2d6ff67c35d3f0247b18a4d6b672986daf8, 0xc90ff3da3c08edcc091d972c0a531d35dd4f9d0131be7db90166306dadbf29705f6ea30adb68064245ceed18245f0b8f0bee10cab9236013447c2cd6fce8839b07),
  (0x11bf0529d16130418ea306f6f22c6ceca92f801104f2d8b8d094254627ed4a785a81d1c9b70a881d7703d143282404673dae3362d2a01d9a152d00804524043c91d, 0x1d0225ee26a4cd4f8890ba63111fe7f302f156a5ea63bb333a0126b0ebab8b1481979908f8f76387f9bcb08d922ae11ae49b402cacceaa0860bfa1e73fd6d8f9fa8),
  (0xf024bf88d53a2655993c260b9914bb8c4dd91efb7bb9cef2bc5935e6e2ad11681e04e130893220ff7ca2d6cf897010805ff8295455aa280fffe070a145e4ffac9b, 0x529655b8c3b43029e1ae0aa78eed5f94c61e59bac0a7cb0f839624ac18672be103c91b8f40cdb22a56fa08a7bac3acbfdadfcd0b6e90bab4cf1ff2439ccc9c279a),
  (0x8670da1ac7de1a0f566f6049267101b13253240d523c5227e1c67b9ec8e12467bc16442a63917e57262525d8caf37d121197ca8dfdabf93bbd2172a8aa81a7b4c3, 0xc7561c207037c7469fe539f2aa7a1abed1482022cd5efbb12d42922ebcf7ff687fa36f240277288d74d4cbc52a585ca3c4ca55c626eabc48de8d0c56be53e7dcdd),
  (0x17777d747971932418fc1c1982d60428399c6701879591e52f03b11ead69801a39333c80c2c53d2590e53e343871d900fa3999560bf8bd025896db672c63a46caef, 0x8d1603620e0ae71c5a3ec0a913e15b6c6f119f316acae65c550422ac16ab6d27bd3cc654abf4f69ae01260ba581142b875b5afe599059eb5c5a4f615a05b4fa0ec),
  (0x11a9ed96c86f7974f3aab5d9fec1a96fcd26b6c9c506a9d82d0f4665c460e84d1364da6f4677315c7d8e69f4711816427f037c788724c8787387d5f8e474538e761, 0x1ccd8a442be862c8ffe395787ded5e54a0618459af75b3e40eb1e2278e10970dfccae69a50294aed520f7ce5bec02e60ac67d08b6d8f4f08b6becff7179a66d7ac),
  (0x1333a7acdc9a7928e04f93da968d44893b9d4c41cbf504fec3615043ead7be6499e2913a55d39cb2ae3f4d7b6c6f7ba4ca389489935989e4a0a3480d58caa4bec3, 0x57c71435351414083b96f43a65a6dae43f3af6ed35741b88ab77d2934d2940d262ddd6cba0c2dc16fc7386a0a6284ae0e6a6d0b17937426bdcc865844f48219a09),
  (0xc34cc3f05794732ec92d5894f2bb30ed5abd651f19ba2c39ccfb26d52f8d1dad9c6a2f900f2a351a0365a54b87f6ecbd5eb4265c4f825fa293394d510624891f36, 0x1644949379f03a9a91672065b99f34e1c5fcab52531123cb82fbd74ecefce16a6a644d28a5d7518ba0c0a92cdf03995d1094ce76352d52329c88c03ccdc9bfec4ff),
  (0x6c88a94f055e3e844a5c8ab2d255550c91e285da4285203855a0fb51a9e14c0321260ee1d529a83fa6bbd917775abbf64cf39bdb10fed827feb3ee676376229445, 0x13ccd791d4e5425099bc19ae28d5856207eaf4ace63e4302fc23786be8fff4a93f9a189aa9bc1a0b0758ec0a26aeec26e5893632bfb5132eb84e2c20af1885e1b36),
  (0xaea2eb8fc012254f0978508fa279f2187cd9f8869586b85bc4e6a19633eb3be7d179c2e1982121a50483e65cfaab7d5b23e5df9129588059d044edf8be84357b3f, 0xfe1fdd53c6a8ce296fdba0dcde44bc4ea3b8fe1a6187d1a0137ca017c24159e5ef7246b0614085bad55294a8e42997c68d95b4c2682c78669fb1a6704e2797d3fa),
  (0x10495bf91f44f1a6ea0adf74074775f38c527f02177823b5d8dfbc5b18338aed2a5e3b5a94158d1c97c01720a0ad622c7d44d50d98948d262b54f0e025fa2302041, 0x1cfc22eff26bdcdf45a4663139381057b1a25fbca4bd50e44d144fa528275e54993dc99e546ebd66975077000491e00bac9a75b296b6c27631df9cd82998e2d6ab2),
  (0x1c6fbcb06c48eeee4e4a2479b22a6b3f2c451503afabb66cd7eb53b8858f9ed8925c6c025915b3c7eeecb70fe5c64bf111a76e8c23501aed4223519394e7f6b9b0b, 0x1b1e838b3f2e9793ae0994ea31c47d7c8d022ef41af1fa7183a88f9176e1e0ef24cb19efc72a773262710a1e7541e2b80ee1895fb6877671ddc29f2ff47198bb516),
  (0x19f8b8f51e0c91fa6d8cfecc6f94ce28d029ba195fc3cacda0dcd989df35e548e220e6d1cee02a16cc216e09f8b554f85dbe15b72b9938fa0e239f73a5667d26eac, 0xdd12ccf29a91ba87c811da7502781a80766e94a20beabf2c9d472fb203c1e2d62a2d1e47946ea54f2a3f5ec772f2ef952676514d33fe83b78179f455b2c1a33bd9),
  (0x138719eda3c1f02406f66e9c51167673f8d24bd8f9ffb45acfc480102231420d76a20b22a2f64e2a2495e0ecae945f8df55baa56999adb64049e7bbf4a8d2249935, 0x1646e05507b14613e5c05fe6ea4e85bd28920d682e4daea8f313e3505c0396f9c18f97a730e5897ed7e0d4ae93896c3b0092b82612a54c1db4e56f88274d07c2fdf),
  (0x21cbc72e9e60f7c4366f478d9b2a604fb866a7f2a156925281efd505fe9cfec7b78f49dbdcf4694014cfdd909ef3825b8258a99a0f9cc76debb5f5385146d39a88, 0x17dd62addf5b9ddacb3b77f5ba9485890e0780c73e416bbcf57c667f078688df0ccb01480c73a66b233778bd5f1c700e94a74d5cd73c8bce1435bf75682d9c31e98),
  (0x96d2731f41d1091a6dfe41bd4563355fa68cab6b445a741d25a7b344939505580c2648a59a2ad78517f67c3f7164fc4c706ac5ae1344f0e094173ab94cd4820fa0, 0x1dacc0960d696f0aeab1fd62dbcbc5b7dc3f648cc7c9050ddad675a8e31f88e60478e9207bcf84fa4bcf3ac57b5e3b526a565fa978b80070b032550a62286e4f90d),
  (0xeaa65fdfcdebcceea3705484e5e67fd032551f4a8e3e2852516e7e797ae1668e1cdc038772b996b1796f6037646798ba3c6d74b1e2a4689d58ddd7a0733f0741e6, 0x1a87e00686f88caade23f61acbd3a1fb8eebb594d0eb9ea28ed99630ac3521ce597063f818bade7d232d9d6af7100d3d90c25030e6abbe1fd2433a1c053acfc4123),
  (0xe0543b69a862685a03555077aaa6c0a8b959039f352a95ac2cdb1b7f432f0b3d5901d2a8f0bad34df36013f2ba7aae1124882a2421d189500587daa931dbbc43b6, 0x280d0b0d8ae90e675d25ce40cef290a27e126d517b1f5105381117a9fc130e01ecd1e56d52068741ab8c434c7637d9fd85691c1f18930fa171bb104059ec48d2af),
  (0x1e145e9325b97b8c9b57ca940d8a918f320b0b6f7d1757b001016ab4838922f8fa9e74d6892f859df2aee3d2c3151d5b1d604c4f43d907aa44a93d61c073ca98249, 0x9a6eb25e34e0a1bf9242947eb68a5706839377f4464dca0ffec7ce019a9b05f5382ccbf668b1e674033929db79060e2db1c34532048fc0eb89db18d7bf37316056),
  (0x4427ebcd24437e9e6621af8de713ad271dc168a8fda2075162944a76da0bff84c797cd528272e431ed0862c67e5ea7dec58ed41be47b6448fb8b60dc2df6130e66, 0xb97a97987c3f882833e4ef55c263b6aa2447ad42e6f804242147320eacb450efed923571173410d116b7e7cff44db4a4b45128a9febafa8850399007d74c7b3dc7),
  (0x178a341dd2178b2c871634a724e4359328958b761e2bb316fa8960efc2bd69f903fa88fb367418524a2ef105aade1b517a4ad00daccf36bb0cc58241d2f43416440, 0x57b236cc58708be977015a5da5d0a2a3c5644134585b456a100f387e9d7e48f2718c6987a70f7b3b9a7f5a005b2ebc04f253767dbc0ee348c029de72f83261324c)
]

private def p521Shifts30 : List (ℕ × ℕ) := [
  (0x835f426168dd0418615070cf9ab9e172a3536a78d877ce8d0c1bbb7499ef9cf14a6f7ecbc187d02007e35dd807d37319d7860d6a6a2073edec823cc1d49770ef56, 0xb855b7d7d295bf84b01f3e70f8d0c381eb9bcf610d352c7252c57cc644edea8e85208f6726d807126e13f1f7c9103804ae464a974b010fca00b45581b1ec3a7796),
  (0xbf1d07709c04ba8ed378ad6a46ab3126ad26e674df95ae4bb30a982a160650e0d60eeb77cf676a67da3048a2619a170f79a515543b438eee9eb76e9a14e4568b64, 0x140a1bf8a0063654d68409c42519b326f0841e56cc75a77ba89b18fcad80a6a4cc82fefae5266da6b668dbfd9ca6f5c3d13e5febbca06c9c014535f7b44ccee190f),
  (0x5f5217a2ac7661ff8d233c7fb75c03d8549905db75e2cb34a8e0d3c170afc83b4a598f5b332d1d3a08745b65fa42ddb7ada31131a81f2f1c7fa6f2d3f0340d28f, 0x6d2ed5067bee3bd2bd74f306192a52a8723e398def647042dde8ca2e2fa0698eae990f36f07224f06dfa032f8fb22a8ac8df95caa7d8902c181d9284e4fcde8c3b),
  (0x125c1ba22a3bc5a323ac3b449cc7f78759e09bfcce5c8622373b476a6f3d6ccc21edce5da78339e39ef9737b12a6329bb572fdfb1da66c9cde140c775bf824461ac, 0x1fccc16d9174e7972a35a11ee076e53f0e03da68a02a2a48c4cf2c1b567787980a0c16b28fc000846f9a411676dcbaada7a54599053966154cdcc3f857098e0789a),
  (0x795842088b24b7e0cb20f3aea1bd5c11804f6b8d1fb5e97a1aa345e5fd9b5a93d37c76c6efb219c756e415398749c3dfb4597a45c93f93fb233e3ae2abf9ff80cb, 0x13e98b854d4a50ce9ccbda57c5c3e1efdfeccd6c3f796ae15f6063e4da1ec681921407d006d03565bfedf26177859808510be07f372937b7e33a41131faf94912ef),
  (0x1383175f6c91b05864935975b560c50c1e57ddf47f8b33deccf8f7af99d5858fefb7b61788c6caf7a38e4dbb8d53217258203d28030b0d898e7d4aecd14504ac7d5, 0x9148c2a08ce524015471fad093fc9bf79069543e712fa9ac540e80425dcf3c9193a064e56d7df8054ab96f982ef2eba140c4f3cf839801da53399a79ad9362371),
  (0x1070b96141930a247f8845a446986559b3d50128fdf1e5b53db68dd544ce9b2fa83f65c3449308d2a3bf13de53d2fe94535a81d705c57c05d8f087edf5e256bf670, 0x8673f3f455c230e82ee2a1570de3c323f03d86309196e655f8161426bbb7dd8eb298e07ef5614979ec47d5ee572606043ea8822ae50a71363a088d44beb6264af5),
  (0x14147d7be30f6d1375002ce98818ea755c2c77e21ff3ac28594f6fbee1b5b7e9e34dbcd1d6260c8925cc857e1c17c371bc9d9fbb67d57d4e549ba56a95709fab0a6, 0x88d3b81f3e2927ad4a1da26fd38e7d849cbca3806db8a7c3225f3023a126f07c3c916d86d04501f154febafdfef69909d69abc94fbf9012a467fd4936b7cd818d7),
  (0x1c7f9a71a631b5bd455dc446e189fe1f3c72ec6532057f764dcdaef54c6879cf8a9bf1f2b223a86d3dfd0742260b5fe2f3f8593c16c0a67f11ecd568d495fe78f40, 0x7eda4914870bc39ca9f8866463f69b027c47812fc2b18725baf0e8f1d8f69bc8edc8021669e0d1a720337345fdde56eb5a9f95676f6b95a44d2c4e2245a732db49),
  (0x106f8c55ad3c7a5537bcf246cc04b2f9c18d929d9904f5c226040e354e2bf2c8ddd8b4bd9b2e8ef8628c82ca85fcad58976c1598081a02f58a73f5575dcdefd44e0, 0xd38f6ad74ae9ef85930c67f59f84f983a33e9b20cba5e00c29f9730ca726e694cd95ae14fe555e6db21f73ec1f0f07200c8c1e5c24026e8d6492c792842a0ebcc3),
  (0xfdc394e099955c1b801265bd6f3931c62327a8ee0ac7f47274835c4c0d79fbe967bae522b0cb2422b52e0e177e008581e6a4e7316286e992e9c0d1da72ba6e9e6c, 0x9945cd162b30044f66e18b943730901b2baedaf1960d9b8d57eb10b8b513ed262ccde27fae51bc85dbd0b97b1ff9bbca5e9f403ba5420ec8ccd8ef4ad847ebe914),
  (0x1bbccb0b7bfdc7ee8749c5f4b31f38ff30dda4e681f7beb6394f5280e8c582db9ddee87fc78a1cbbd10fb8ce8891f37c77c2a369cefb26057076ba5f1ba1155acf7, 0x12e9911ac1d25e69a5931292d4f1216f9850b0ebdacafd09ed45ee0b6aeafb65720405befc7b24046330a2eaa67dbffa90eae8aa61fc0ac93de534e762a5d5c301d),
  (0x116d488563e59d7667c7caf5fc583f8465b5b037379bdfb279745c24201e5fc05c0b639f19d2333eb5edd20a13ef2645b1a9a1bacf96da4599df78141e6babfbf30, 0x1e4011802a6a74eeea245b99b9793e3c352c743d83f5d2d224c1dfdac4201e81f02d1f548bf3a0c8454489ab7b2c8057752c02d46113d6226b7ae942fca9a88d770),
  (0x161c05e804bb8db4dc163b71527207532cfe1121b2e484178e0f2d25ddcfe4afacd4ef8c08e6993a64f37848601f05048a5977f2276f06244f605fae47e93bc6319, 0x1045848018aade1266f81b80050cc9d14664f5d1fc2be57d36b85dbc9b18e52e6928d7df152093dd09f0a14340b07b86f59f300c1664cac55fb0c306795aa82b183),
  (0x17acfe62e5445d8a8f59a6a2ea113dacd4dc3318a385fb9fe1d55d3168dd980a65fa987fd919496e8d9f4ffd4c2fc1aeb7f336107ba4d585d9c4299853f15acdc47, 0x53aabcbc76b01c4220bb1464236c1bf45216a77602c01b3ca24b3c5e0922bdeed4103b16d5fe8fc0d730001a5f5677a55c0afe816b96be3dfa928b09fe1040589),
  (0x437f21d46ba7c8fe1c45ccd2f4bf29172b882580e0868314c43cad730dc5205ba6419eca5a7160b816ef4286085226f0acee7e1afc7d18f0965a048e75f9702a40, 0x1be150ece24ad8500a2cfbeb3d4efbee9e37af65be850de07371e0cb30e561969e5b66503635d66d2d8bcc3a478676df023b4b6a1fe7b55cdbbd6f472a02618983d),
  (0x12fed5de8ade65a035c30489b5de1871772e65935b40a806183017ee3f9b703b28ee7fc0dfe7f7a688e978ea56851587f7eea6095153b728af4ae0cc1875d2a05e2, 0xabc8b6dd16ec8d950cf086926c3f4fe9e5af17f150f06bcf5c30296f7736f5326416176163ff86622b429e84893744d4cddb603a666c63688ad1326de2ed02a90b),
  (0x114ea7091c3d804bf6e96a6105623b39e6c71892658fdaab2684d0a824414e1fa3862e5fac9b77c5684b501231e30e05b0398da5e449847a0ffcede758856af8aa5, 0x3f53c7d1d7e57440ffa44374ab2c87e27194ac33171da53d7643a1743a3a60b02b9e3d273beec95c2cad7f7006abafc71047d807676f64529536d924e1fb241468),
  (0xab9ce08df3b7e33da7f1d9a1100c5b604ed3dd892c9bd948a05e5662cbce891f7814c04b4e275cb3bd8cb3621590fe53d796131887f0729f979c0264fd2939d41a, 0x16418e25f7ec39a96e3a98aad917354e79ec07bba4dbc8ba7d3ee6118490e31dba9aaef05d62febaec7ff0dfb4b3d903eeb93bb5451873264ff44e50f7e9c9ce1fc),
  (0xbcaa1a7c6ffdaad6cd016ac939c02c80b945d32929c9ee5aee5ac36a9e33d0832d7534a0b7e21fc98abfec07603b14caad38d1c050684a51ffd2e560b16c353e72, 0x12a67fabf6e32dde2941c86d2791a23fdac63bed1b2bf4a221d4772c1dcc18aa0dca9d00bde61ab5ccb191e162147638770610a49f6b2d153d16ac516e8e0c270d0),
  (0x1538c5d7bcde84f8c886eb3f4fa97c668842106a9015eef861eb77cf101ed9d4b4320521ec6543d7a05b6f3d981c83da2c7a21cf105d015b89de899af79840c3bee, 0xec45d0153c10d9b8722265dc5e61c2cbd1b044eb4bc517c8225c4ecca965662e3ceb3c8b13ebaad04f1ec53ceda11159f3657ffd67cd6d3930349ee1f72ac957da),
  (0x14810a7db5108553817eaf927350ecc1c61d919fce8c8c50a832084d481c117a0adcc176aee8e516a3f3316510cabc49c54de0ca3257c99272d3acbc559d330de9c, 0x117c4e25ebe6e30ec08c8406e69510cb43ba1b4d3bb95ea7832674143869084dacd7b63830e52e0f584c62b42a51c8c78596b940287964fe163c11428bad2e04171),
  (0x15a2d8343257ffb25395611c2ac532e8e6e69e97b351aa4d49e91a18fb67d69b581dbb8a47cca33c699d45fa70422ffbbcb26d5587e54b91ff5fd0f8d1bbd832b0f, 0x195723bf891f664bc3c0e80b86566bda2620145231e026dd21f649eccdfcdf38a23dd893b70aee35a60eb76372766da60134b1eac969c5dded228960fe45e2397fc),
  (0x15995c07c3872ea58990eb7680736b772f83e5acffbc39bde7f9c35183fefe67c254a3dd16adc6e2941e20027181aa01c0f8cf546c548a5a380221997342c6fa3f3, 0x1185c75d8c7f748246ab1cc2283177ebe158ee8b03f1d715380dbc8d476fa8d00410b3a8cee1429cba2be74fe27642fbe8f72cd559b3638cf19bafda6c9c585918),
  (0x1b1ad64e13613f6e6d1c0c34f44726321140d5bcc9289ed7c6aaadb4fbaef2f40bc5e085972ce7c113f334d5e2e371e3959c691c1b092517386e86ed94babc4dfe3, 0x11b7b8429b5a2fcd67af51d59659725838e40e796c92f4a12324b59963bcdea1b07171c33c0cd367731bad780e569784a794816923f5aa41ed4a05553cd0d876ccc),
  (0x1c541f8418ec54fc141042f330d0dd5084bdfbfbe1f20387ff69179e95dbb706df6626c3e73156a824e3f03fdc162c5c9971a687d8a97f3fd66c04890a99747a5f2, 0x153cad754d5047daeaff44c393229a6bc3333d69743e9963deef981d8655a59956962264ed0d0315967726faeaade1befa2d6213bccbb87ae6f624bf5c34fc0f21f),
  (0x1c0b6be6f6a254443af577a2ba26d61ff02d70aa4fee4b542a9470037e36d760d7e28d783fe5bdc9ef7a8d442ac3f9c457a9f573907776b8323881fdc0ae3b17f10, 0x3a048f9769820adcc657b01fff0ae2729cd66706bc0292d386458a2d90bd9b70d06401c1e402cc2ee16162315748c508ebabf801c07085cf4c6280131c34258cfb),
  (0x125b0e0b669aba7af10fe0eaa016c117e89dbf9d9b5ccac585e4cf057bda84221a2c5dab8b46e3f171906e927171f8cb9d9c9d7a57363f83e86b9abb6d653886295, 0x604b16d5fdca2805d5d99dfd4a80b783b460272642bb9d1c349e77c3345d9ee095985ff097c292303863f81f6dd2c59c6cdb7403dcc556bb68c00372a8f4227b2a),
  (0x1612995df47623a481d945bd82fb249853906320295457aaf0df030712c9c64e7e323a651151997f0360ffaefe0883cb2ca1c51e2fb84a62b5613c413632bb30ebf, 0xdacc2bfe77d5d59061b2509ec8ce0cac3728075524d83324a8e49be2af3da93780be99e43782475340a602554376092232dbb275c578d200e9069d0bfc0148074c),
  (0x4427ebcd24437e9e6621af8de713ad271dc168a8fda2075162944a76da0bff84c797cd528272e431ed0862c67e5ea7dec58ed41be47b6448fb8b60dc2df6130e66, 0x14685686783c077d7cc1b10aa3d9c4955dbb852bd1907fbdbdeb8cdf1534baf10126dca8ee8cbef2ee94818300bb24b5b4baed75601450577afc66ff828b384c238)
]

private def msubP521_46 (a b : ℕ) : ℕ :=
  (a % p521_p + p521_p - b % p521_p) % p521_p

private def checkAffDbl46 (P₁ P₂ : ℕ × ℕ) : Bool :=
  let (x₁, y₁) := P₁
  let (x₂, y₂) := P₂
  let s := msubP521_46 (3 * x₁ * x₁) 3
  let d := (2 * y₁) % p521_p
  decide (x₂ < p521_p) && decide (y₂ < p521_p) && decide (y₁ ≠ 0) &&
  decide ((s * s) % p521_p = (((d * d) % p521_p) * ((x₂ + 2 * x₁) % p521_p)) % p521_p) &&
  decide ((d * ((y₂ + y₁) % p521_p)) % p521_p = (s * msubP521_46 x₁ x₂) % p521_p)

private def checkAffAdd46 (P₁ P₂ P₃ : ℕ × ℕ) : Bool :=
  let (x₁, y₁) := P₁
  let (x₂, y₂) := P₂
  let (x₃, y₃) := P₃
  let s := msubP521_46 y₂ y₁
  let d := msubP521_46 x₂ x₁
  decide (x₃ < p521_p) && decide (y₃ < p521_p) && decide (x₁ ≠ x₂) &&
  decide ((s * s) % p521_p = (((d * d) % p521_p) * ((x₃ + x₁ + x₂) % p521_p)) % p521_p) &&
  decide ((d * ((y₃ + y₁) % p521_p)) % p521_p = (s * msubP521_46 x₁ x₃) % p521_p)

private def checkPowsChain46 : List (ℕ × ℕ) → Bool
  | [] => true
  | [(x, y)] => decide (x < p521_p) && decide (y < p521_p)
  | p1 :: p2 :: rest => checkAffDbl46 p1 p2 && checkPowsChain46 (p2 :: rest)

private def p521Base30_46 : ℕ × ℕ :=
  match p521Pows31.getLast? with
  | some (x, y) => (x, p521_p - y)
  | none => (0, 0)

private def checkShiftsList46 (P0 : ℕ × ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | t, q :: qs, r :: rs =>
      let qSigned := if k0Scalar46.testBit t then (q.1, p521_p - q.2) else q
      checkAffAdd46 P0 qSigned r && checkShiftsList46 P0 (t + 1) qs rs
  | _, [], _ :: _ => false

private def checkShiftScalars46 : List ℕ → Bool
  | [] => true
  | t :: rest =>
      let kt := Nat.xor k0Scalar46 (1 <<< t)
      let d := Nat.sub (1 <<< 521) p521_n
      let okEq := if k0Scalar46.testBit t then decide (kt + (1 <<< t) = k0Scalar46)
                  else decide (kt = k0Scalar46 + (1 <<< t))
      decide (d ≤ kt) && decide (kt < p521_n) && okEq && checkShiftScalars46 rest

private def has3Bits46 (x : ℕ) : Bool :=
  let y := Nat.land x (Nat.sub x 1)
  Nat.ble 1 (Nat.land y (Nat.sub y 1))

private def checkPairWith46 (v : ℕ) : List ℕ → Bool
  | [] => true
  | u :: rest => has3Bits46 (Nat.xor v u) && checkPairWith46 v rest

private inductive BucketTrie46 : Type
  | leaf : List ℕ → BucketTrie46
  | node : BucketTrie46 → BucketTrie46 → BucketTrie46

private def emptyTrie46 : ℕ → BucketTrie46
  | 0 => .leaf []
  | d + 1 => .node (emptyTrie46 d) (emptyTrie46 d)

private def WfTrie46 : ℕ → BucketTrie46 → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node L R => WfTrie46 d L ∧ WfTrie46 d R

private lemma wf_emptyTrie46 : ∀ d : ℕ, WfTrie46 d (emptyTrie46 d)
  | 0 => trivial
  | d + 1 => ⟨wf_emptyTrie46 d, wf_emptyTrie46 d⟩

private def lookupTrie46 : ℕ → ℕ → BucketTrie46 → List ℕ
  | 0, _, .leaf xs => xs
  | 0, _, .node _ _ => []
  | _ + 1, _, .leaf _ => []
  | d + 1, key, .node L R =>
      if key.testBit d then lookupTrie46 d key R else lookupTrie46 d key L

private def insertAndCheckTrie46 (v : ℕ) : ℕ → ℕ → BucketTrie46 → Bool × BucketTrie46
  | 0, _, .leaf xs => (checkPairWith46 v xs, .leaf (v :: xs))
  | 0, _, .node L R => (false, .node L R)
  | _ + 1, _, .leaf xs => (false, .leaf xs)
  | d + 1, key, .node L R =>
      if key.testBit d then
        let res := insertAndCheckTrie46 v d key R
        (res.1, .node L res.2)
      else
        let res := insertAndCheckTrie46 v d key L
        (res.1, .node res.2 R)

private def insertAllTrie46 (shift : ℕ) : List ℕ → BucketTrie46 → Bool
  | [], _ => true
  | v :: rest, T =>
      let res := insertAndCheckTrie46 v 10 (v >>> shift) T
      res.1 && insertAllTrie46 shift rest res.2

private def checkThreeTries30_46 (L : List ℕ) : Bool :=
  insertAllTrie46 0 L (emptyTrie46 10) &&
  insertAllTrie46 10 L (emptyTrie46 10) &&
  insertAllTrie46 20 L (emptyTrie46 10)

private def buildDiffVecLoop46 (bitIdx : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | d :: rest, bitPow, acc =>
      let acc' := if d.testBit bitIdx then Nat.add acc bitPow else acc
      buildDiffVecLoop46 bitIdx rest (Nat.mul bitPow 2) acc'

private def buildDiffVecFromPairs46 (dx dy : List ℕ) (a : ℕ) : ℕ :=
  if a < 521 then buildDiffVecLoop46 a dx 1 0 else buildDiffVecLoop46 (a - 521) dy 1 0

private def coordDiffVecs30_46 : List ℕ :=
  let (x0, y0) := p521Base30_46
  let dx := p521Shifts30.map fun p => Nat.xor x0 p.1
  let dy := p521Shifts30.map fun p => Nat.xor y0 p.2
  (List.range 1042).map (buildDiffVecFromPairs46 dx dy)

private lemma p521Pows31_head_46 : p521Pows31.head? = some (p521_Gx, p521_Gy) := by decide
private lemma p521Pows31_len_46 : p521Pows31.length = 31 := by decide
private lemma p521Shifts30_len_46 : p521Shifts30.length = 30 := by decide
private lemma p521Base30_eq_46 :
    p521Base30_46 = ((p521Pows31[30]'(by decide)).1, p521_p - (p521Pows31[30]'(by decide)).2) := by
  decide
private lemma p521Pows31_ok_46 : checkPowsChain46 p521Pows31 = true := by decide
private lemma p521Shifts30_ok_46 :
    checkShiftsList46 p521Base30_46 0 p521Pows31 p521Shifts30 = true := by decide
private lemma p521ShiftScalars_ok_46 : checkShiftScalars46 (List.range 30) = true := by decide
private lemma coordDiffVecs30_tries_ok_46 : checkThreeTries30_46 coordDiffVecs30_46 = true := by decide

private lemma msubP521_cast_46 (a b : ℕ) :
    ((msubP521_46 a b : ℕ) : ZMod p521_p) = (a : ZMod p521_p) - (b : ZMod p521_p) := by
  unfold msubP521_46
  have hbp : b % p521_p ≤ p521_p := le_of_lt (Nat.mod_lt b p521_p_prime.pos)
  have hle : b % p521_p ≤ a % p521_p + p521_p :=
    le_trans hbp (Nat.le_add_left p521_p (a % p521_p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private lemma two_ne_zero_zmod_p521_46 : (2 : ZMod p521_p) ≠ 0 := by
  intro h0
  have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
  have hle : p521_p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < p521_p := by decide
  omega

private lemma affDbl46_sound {P₁ P₂ : ℕ × ℕ}
    (hy₁ : P₁.2 < p521_p)
    (hns₁ : p521_affCurve.Nonsingular (P₁.1 : ZMod p521_p) (P₁.2 : ZMod p521_p))
    (hstep : checkAffDbl46 P₁ P₂ = true) :
    P₂.1 < p521_p ∧ P₂.2 < p521_p ∧
    ∃ hns₂ : p521_affCurve.Nonsingular (P₂.1 : ZMod p521_p) (P₂.2 : ZMod p521_p),
      (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod p521_p) (P₁.2 : ZMod p521_p) hns₁) +
        (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod p521_p) (P₁.2 : ZMod p521_p) hns₁) =
        WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod p521_p) (P₂.2 : ZMod p521_p) hns₂ := by
  rcases P₁ with ⟨x₁, y₁⟩; rcases P₂ with ⟨x₂, y₂⟩
  dsimp only at hy₁ hns₁ ⊢
  unfold checkAffDbl46 at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hx₂, hy₂⟩, hy₁_ne0⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hx₂, hy₂, ?_⟩
  have hy₁_z_ne : (y₁ : ZMod p521_p) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hy₁, ZMod.val_zero] at hv; exact hy₁_ne0 hv
  have h2y₁_ne : (2 : ZMod p521_p) * (y₁ : ZMod p521_p) ≠ 0 :=
    mul_ne_zero two_ne_zero_zmod_p521_46 hy₁_z_ne
  have hyneg : (y₁ : ZMod p521_p) ≠ p521_affCurve.negY (x₁ : ZMod p521_p) (y₁ : ZMod p521_p) := by
    rw [p521_negY_eq]; intro heq; apply h2y₁_ne; linear_combination heq
  have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns₁) (h₂ := hns₁)
  have hsl : p521_affCurve.slope (x₁ : ZMod p521_p) (x₁ : ZMod p521_p)
      (y₁ : ZMod p521_p) (y₁ : ZMod p521_p) =
      (3 * (x₁ : ZMod p521_p) ^ 2 - 3) / (2 * (y₁ : ZMod p521_p)) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, p521_negY_eq]
    have ha1 : p521_affCurve.a₁ = 0 := rfl
    have ha2 : p521_affCurve.a₂ = 0 := rfl
    have ha4 : p521_affCurve.a₄ = (-3 : ZMod p521_p) := rfl
    rw [ha1, ha2, ha4]
    have hnum : 3 * (x₁ : ZMod p521_p) ^ 2 + 2 * 0 * (x₁ : ZMod p521_p) + (-3) -
        0 * (y₁ : ZMod p521_p) = 3 * (x₁ : ZMod p521_p) ^ 2 - 3 := by ring
    have hden : (y₁ : ZMod p521_p) - -(y₁ : ZMod p521_p) = 2 * (y₁ : ZMod p521_p) := by ring
    rw [hnum, hden]
  have hX_z : (3 * (x₁ : ZMod p521_p) * (x₁ : ZMod p521_p) - 3) *
      (3 * (x₁ : ZMod p521_p) * (x₁ : ZMod p521_p) - 3) =
      ((2 * (y₁ : ZMod p521_p)) * (2 * (y₁ : ZMod p521_p))) *
        ((x₂ : ZMod p521_p) + 2 * (x₁ : ZMod p521_p)) := by
    have hz := zmod_p521_eq_of_mod_eq hX_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat, msubP521_cast_46] using hz
  have hY_z : (2 * (y₁ : ZMod p521_p)) * ((y₂ : ZMod p521_p) + (y₁ : ZMod p521_p)) =
      (3 * (x₁ : ZMod p521_p) * (x₁ : ZMod p521_p) - 3) *
        ((x₁ : ZMod p521_p) - (x₂ : ZMod p521_p)) := by
    have hz := zmod_p521_eq_of_mod_eq hY_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat, msubP521_cast_46] using hz
  have haddX_eq : p521_affCurve.addX (x₁ : ZMod p521_p) (x₁ : ZMod p521_p)
      (p521_affCurve.slope (x₁ : ZMod p521_p) (x₁ : ZMod p521_p)
        (y₁ : ZMod p521_p) (y₁ : ZMod p521_p)) = (x₂ : ZMod p521_p) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have ha1 : p521_affCurve.a₁ = 0 := rfl; have ha2 : p521_affCurve.a₂ = 0 := rfl; rw [ha1, ha2]
    field_simp [two_ne_zero_zmod_p521_46, hy₁_z_ne]; linear_combination hX_z
  have haddY_eq : p521_affCurve.addY (x₁ : ZMod p521_p) (x₁ : ZMod p521_p) (y₁ : ZMod p521_p)
      (p521_affCurve.slope (x₁ : ZMod p521_p) (x₁ : ZMod p521_p)
        (y₁ : ZMod p521_p) (y₁ : ZMod p521_p)) = (y₂ : ZMod p521_p) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, p521_negY_eq, haddX_eq, hsl]
    field_simp [two_ne_zero_zmod_p521_46, hy₁_z_ne]; linear_combination -hY_z
  have hns_add := WeierstrassCurve.Affine.nonsingular_add hns₁ hns₁ (fun ⟨_, h⟩ => hyneg h)
  have hns₂ : p521_affCurve.Nonsingular (x₂ : ZMod p521_p) (y₂ : ZMod p521_p) := by
    rw [← haddX_eq, ← haddY_eq]; exact hns_add
  refine ⟨hns₂, ?_⟩
  rw [hadd]
  have hsome_eq : ∀ {a₁ a₂ b₁ b₂ : ZMod p521_p}
      {ha : p521_affCurve.Nonsingular a₁ b₁} {hb : p521_affCurve.Nonsingular a₂ b₂},
      a₁ = a₂ → b₁ = b₂ →
      WeierstrassCurve.Affine.Point.some a₁ b₁ ha = WeierstrassCurve.Affine.Point.some a₂ b₂ hb := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hsome_eq haddX_eq haddY_eq

private lemma affAdd46_sound {P₁ P₂ P₃ : ℕ × ℕ}
    (hx₁ : P₁.1 < p521_p) (hx₂ : P₂.1 < p521_p)
    (hns₁ : p521_affCurve.Nonsingular (P₁.1 : ZMod p521_p) (P₁.2 : ZMod p521_p))
    (hns₂ : p521_affCurve.Nonsingular (P₂.1 : ZMod p521_p) (P₂.2 : ZMod p521_p))
    (hstep : checkAffAdd46 P₁ P₂ P₃ = true) :
    P₃.1 < p521_p ∧ P₃.2 < p521_p ∧
    ∃ hns₃ : p521_affCurve.Nonsingular (P₃.1 : ZMod p521_p) (P₃.2 : ZMod p521_p),
      (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod p521_p) (P₁.2 : ZMod p521_p) hns₁) +
        (WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod p521_p) (P₂.2 : ZMod p521_p) hns₂) =
        WeierstrassCurve.Affine.Point.some (P₃.1 : ZMod p521_p) (P₃.2 : ZMod p521_p) hns₃ := by
  rcases P₁ with ⟨x₁, y₁⟩; rcases P₂ with ⟨x₂, y₂⟩; rcases P₃ with ⟨x₃, y₃⟩
  dsimp only at hx₁ hx₂ hns₁ hns₂ ⊢
  unfold checkAffAdd46 at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hx₃, hy₃⟩, hxne⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hx₃, hy₃, ?_⟩
  have hx_z_ne : (x₁ : ZMod p521_p) ≠ (x₂ : ZMod p521_p) := by
    intro heq; have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hx₂] at hv; exact hxne hv
  have hd_ne : (x₂ : ZMod p521_p) - (x₁ : ZMod p521_p) ≠ 0 := sub_ne_zero.mpr hx_z_ne.symm
  have hd_ne' : (x₁ : ZMod p521_p) - (x₂ : ZMod p521_p) ≠ 0 := sub_ne_zero.mpr hx_z_ne
  have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_z_ne hxy.1) (h₁ := hns₁) (h₂ := hns₂)
  have hsl : p521_affCurve.slope (x₁ : ZMod p521_p) (x₂ : ZMod p521_p)
      (y₁ : ZMod p521_p) (y₂ : ZMod p521_p) =
      ((y₂ : ZMod p521_p) - (y₁ : ZMod p521_p)) / ((x₂ : ZMod p521_p) - (x₁ : ZMod p521_p)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_z_ne]
    field_simp [hd_ne, hd_ne']; linear_combination
  have hX_z : ((y₂ : ZMod p521_p) - (y₁ : ZMod p521_p)) * ((y₂ : ZMod p521_p) - (y₁ : ZMod p521_p)) =
      (((x₂ : ZMod p521_p) - (x₁ : ZMod p521_p)) * ((x₂ : ZMod p521_p) - (x₁ : ZMod p521_p))) *
        ((x₃ : ZMod p521_p) + (x₁ : ZMod p521_p) + (x₂ : ZMod p521_p)) := by
    have hz := zmod_p521_eq_of_mod_eq hX_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, msubP521_cast_46] using hz
  have hY_z : ((x₂ : ZMod p521_p) - (x₁ : ZMod p521_p)) * ((y₃ : ZMod p521_p) + (y₁ : ZMod p521_p)) =
      ((y₂ : ZMod p521_p) - (y₁ : ZMod p521_p)) * ((x₁ : ZMod p521_p) - (x₃ : ZMod p521_p)) := by
    have hz := zmod_p521_eq_of_mod_eq hY_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, msubP521_cast_46] using hz
  have haddX_eq : p521_affCurve.addX (x₁ : ZMod p521_p) (x₂ : ZMod p521_p)
      (p521_affCurve.slope (x₁ : ZMod p521_p) (x₂ : ZMod p521_p)
        (y₁ : ZMod p521_p) (y₂ : ZMod p521_p)) = (x₃ : ZMod p521_p) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have ha1 : p521_affCurve.a₁ = 0 := rfl; have ha2 : p521_affCurve.a₂ = 0 := rfl; rw [ha1, ha2]
    field_simp [hd_ne]; linear_combination hX_z
  have haddY_eq : p521_affCurve.addY (x₁ : ZMod p521_p) (x₂ : ZMod p521_p) (y₁ : ZMod p521_p)
      (p521_affCurve.slope (x₁ : ZMod p521_p) (x₂ : ZMod p521_p)
        (y₁ : ZMod p521_p) (y₂ : ZMod p521_p)) = (y₃ : ZMod p521_p) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, p521_negY_eq, haddX_eq, hsl]
    field_simp [hd_ne]; linear_combination -hY_z
  have hns_add := WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ (fun hxy => hx_z_ne hxy.1)
  have hns₃ : p521_affCurve.Nonsingular (x₃ : ZMod p521_p) (y₃ : ZMod p521_p) := by
    rw [← haddX_eq, ← haddY_eq]; exact hns_add
  refine ⟨hns₃, ?_⟩
  rw [hadd]
  have hsome_eq : ∀ {a₁ a₂ b₁ b₂ : ZMod p521_p}
      {ha : p521_affCurve.Nonsingular a₁ b₁} {hb : p521_affCurve.Nonsingular a₂ b₂},
      a₁ = a₂ → b₁ = b₂ →
      WeierstrassCurve.Affine.Point.some a₁ b₁ ha = WeierstrassCurve.Affine.Point.some a₂ b₂ hb := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hsome_eq haddX_eq haddY_eq

private lemma powsChain46_represents_aux :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ),
      checkPowsChain46 L = true →
      (match L with
       | [] => True
       | P :: _ => P.1 < p521_p ∧ P.2 < p521_p ∧
           ∃ hns : p521_affCurve.Nonsingular (P.1 : ZMod p521_p) (P.2 : ZMod p521_p),
             zmodSMul p521_n (k : ZMod p521_n) p521_G =
               WeierstrassCurve.Affine.Point.some (P.1 : ZMod p521_p) (P.2 : ZMod p521_p) hns) →
      ∀ (t : ℕ) (ht : t < L.length),
        L[t].1 < p521_p ∧ L[t].2 < p521_p ∧
        ∃ hns : p521_affCurve.Nonsingular (L[t].1 : ZMod p521_p) (L[t].2 : ZMod p521_p),
          zmodSMul p521_n ((k * 2 ^ t : ℕ) : ZMod p521_n) p521_G =
            WeierstrassCurve.Affine.Point.some (L[t].1 : ZMod p521_p) (L[t].2 : ZMod p521_p) hns
  | [], _, _, _, _, ht => by simp at ht
  | [_], _, _, hhd, t, ht => by
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0; simpa using hhd
  | P₁ :: P₂ :: rest, k, hchk, hhd, t, ht => by
      unfold checkPowsChain46 at hchk; simp only [Bool.and_eq_true] at hchk
      cases t with
      | zero => simpa using hhd
      | succ t' =>
          obtain ⟨_, hy₁, hns₁, hpt₁⟩ := hhd
          obtain ⟨hx₂, hy₂, hns₂, hdbl⟩ := affDbl46_sound hy₁ hns₁ hchk.1
          have hpt₂ : zmodSMul p521_n ((2 * k : ℕ) : ZMod p521_n) p521_G =
              WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod p521_p) (P₂.2 : ZMod p521_p) hns₂ := by
            have h2k : ((2 * k : ℕ) : ZMod p521_n) = (k : ZMod p521_n) + (k : ZMod p521_n) := by
              push_cast; linear_combination
            rw [h2k, p521_zmodSMul_add, hpt₁, hdbl]
          have hrec := powsChain46_represents_aux (P₂ :: rest) (2 * k) hchk.2
            ⟨hx₂, hy₂, hns₂, hpt₂⟩ t' (by simp at ht ⊢; omega)
          have hmul : 2 * k * 2 ^ t' = k * 2 ^ (t' + 1) := by rw [pow_succ]; ring
          simpa [hmul] using hrec

private lemma p521Pows31_represents_46 (i : ℕ) (hi : i < 31) :
    (p521Pows31[i]'(by rw [p521Pows31_len_46]; exact hi)).1 < p521_p ∧
    (p521Pows31[i]'(by rw [p521Pows31_len_46]; exact hi)).2 < p521_p ∧
    ∃ hns : p521_affCurve.Nonsingular
        ((p521Pows31[i]'(by rw [p521Pows31_len_46]; exact hi)).1 : ZMod p521_p)
        ((p521Pows31[i]'(by rw [p521Pows31_len_46]; exact hi)).2 : ZMod p521_p),
      zmodSMul p521_n ((2 ^ i : ℕ) : ZMod p521_n) p521_G =
        WeierstrassCurve.Affine.Point.some
          ((p521Pows31[i]'(by rw [p521Pows31_len_46]; exact hi)).1 : ZMod p521_p)
          ((p521Pows31[i]'(by rw [p521Pows31_len_46]; exact hi)).2 : ZMod p521_p) hns := by
  have hpows_hd : match p521Pows31 with
      | [] => True
      | P :: _ => P.1 < p521_p ∧ P.2 < p521_p ∧
          ∃ hns : p521_affCurve.Nonsingular (P.1 : ZMod p521_p) (P.2 : ZMod p521_p),
            zmodSMul p521_n (1 : ZMod p521_n) p521_G =
              WeierstrassCurve.Affine.Point.some (P.1 : ZMod p521_p) (P.2 : ZMod p521_p) hns := by
    cases h : p521Pows31 with
    | nil => trivial
    | cons P tl =>
        have hhd := p521Pows31_head_46; rw [h] at hhd; simp at hhd; subst hhd
        exact ⟨by decide, by decide, p521_G_nonsingular, p521_zmodSMul_one p521_G⟩
  simpa only [one_mul] using
    powsChain46_represents_aux p521Pows31 1 p521Pows31_ok_46 hpows_hd i
      (by rw [p521Pows31_len_46]; exact hi)

private lemma nat_sub_p521_p_cast_46 {y : ℕ} (hy_lt : y < p521_p) (hy_pos : 0 < y) :
    p521_p - y < p521_p ∧ ((p521_p - y : ℕ) : ZMod p521_p) = -(y : ZMod p521_p) := by
  refine ⟨by omega, ?_⟩
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, show p521_p - y + y = p521_p by omega, ZMod.natCast_self]

private lemma affPoint_neg_nat_sub_46 {x y : ℕ} (hy_lt : y < p521_p)
    (hns : p521_affCurve.Nonsingular (x : ZMod p521_p) (y : ZMod p521_p)) :
    p521_p - y < p521_p ∧
    ∃ hns' : p521_affCurve.Nonsingular (x : ZMod p521_p) ((p521_p - y : ℕ) : ZMod p521_p),
      -(WeierstrassCurve.Affine.Point.some (x : ZMod p521_p) (y : ZMod p521_p) hns) =
        WeierstrassCurve.Affine.Point.some (x : ZMod p521_p) ((p521_p - y : ℕ) : ZMod p521_p) hns' := by
  have hy_z_ne : (y : ZMod p521_p) ≠ 0 := p521_affPoint_y_ne_zero hns
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 => hy_z_ne (by rw [h0]; simp)
  obtain ⟨hsub_lt, hcast⟩ := nat_sub_p521_p_cast_46 hy_lt hy_pos
  have hns' : p521_affCurve.Nonsingular (x : ZMod p521_p) ((p521_p - y : ℕ) : ZMod p521_p) := by
    rw [hcast, ← p521_negY_eq (x : ZMod p521_p) (y : ZMod p521_p)]
    exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hns
  refine ⟨hsub_lt, hns', ?_⟩
  simp only [WeierstrassCurve.Affine.Point.neg_some, p521_negY_eq]
  have hsome_eq : ∀ {b₁ b₂ : ZMod p521_p}
      {ha : p521_affCurve.Nonsingular (x : ZMod p521_p) b₁}
      {hb : p521_affCurve.Nonsingular (x : ZMod p521_p) b₂},
      b₁ = b₂ →
      WeierstrassCurve.Affine.Point.some (x : ZMod p521_p) b₁ ha =
        WeierstrassCurve.Affine.Point.some (x : ZMod p521_p) b₂ hb := by
    rintro _ _ _ _ rfl; rfl
  exact hsome_eq hcast.symm

private lemma p521Base30_represents_46 :
    p521Base30_46.1 < p521_p ∧ p521Base30_46.2 < p521_p ∧
    ∃ hns : p521_affCurve.Nonsingular (p521Base30_46.1 : ZMod p521_p) (p521Base30_46.2 : ZMod p521_p),
      zmodSMul p521_n (k0Scalar46 : ZMod p521_n) p521_G =
        WeierstrassCurve.Affine.Point.some (p521Base30_46.1 : ZMod p521_p)
          (p521Base30_46.2 : ZMod p521_p) hns := by
  obtain ⟨hx30, hy30, hns30, hpt30⟩ := p521Pows31_represents_46 30 (by decide)
  obtain ⟨hsub_lt, hns_neg, hneg_pt⟩ := affPoint_neg_nat_sub_46 hy30 hns30
  rw [p521Base30_eq_46]
  dsimp only
  refine ⟨hx30, hsub_lt, hns_neg, ?_⟩
  have hk0_cast : (k0Scalar46 : ZMod p521_n) = -((2 ^ 30 : ℕ) : ZMod p521_n) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add]
    have hsum : p521_n - (1 <<< 30) + 2 ^ 30 = p521_n := by decide
    change ((p521_n - (1 <<< 30) + 2 ^ 30 : ℕ) : ZMod p521_n) = 0
    rw [hsum, ZMod.natCast_self]
  rw [hk0_cast, p521_zmodSMul_neg, hpt30, hneg_pt]

private lemma checkShiftsList46_get :
    ∀ (t₀ : ℕ) (Q R : List (ℕ × ℕ)) (i : ℕ) (hiQ : i < Q.length) (hiR : i < R.length),
      checkShiftsList46 p521Base30_46 t₀ Q R = true →
      checkAffAdd46 p521Base30_46
        (if k0Scalar46.testBit (t₀ + i) then (Q[i].1, p521_p - Q[i].2) else Q[i]) R[i] = true
  | _, _, [], _, _, hiR, _ => by simp at hiR
  | _, [], _ :: _, _, hiQ, _, _ => by simp at hiQ
  | t₀, q :: qs, r :: rs, i, hiQ, hiR, hchk => by
      unfold checkShiftsList46 at hchk; simp only [Bool.and_eq_true] at hchk
      cases i with
      | zero => simpa using hchk.1
      | succ i' =>
          have hrec := checkShiftsList46_get (t₀ + 1) qs rs i'
            (by simp at hiQ; omega) (by simp at hiR; omega) hchk.2
          simpa [Nat.add_right_comm t₀ 1 i', Nat.add_assoc] using hrec

private lemma checkShiftScalars46_mem :
    ∀ (L : List ℕ), checkShiftScalars46 L = true → ∀ t ∈ L,
      2 ^ 521 - p521_n ≤ Nat.xor k0Scalar46 (2 ^ t) ∧
      Nat.xor k0Scalar46 (2 ^ t) < p521_n ∧
      (if k0Scalar46.testBit t then Nat.xor k0Scalar46 (2 ^ t) + 2 ^ t = k0Scalar46
       else Nat.xor k0Scalar46 (2 ^ t) = k0Scalar46 + 2 ^ t)
  | [], _, _, ht => by simp at ht
  | x :: rest, h, t, ht => by
      unfold checkShiftScalars46 at h; simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl | hmem
      · have hsh521 : 1 <<< 521 = 2 ^ 521 := by rw [Nat.shiftLeft_eq, one_mul]
        have hsht : 1 <<< t = 2 ^ t := by rw [Nat.shiftLeft_eq, one_mul]
        rcases h with ⟨⟨⟨hlo, hhi⟩, heq⟩, _⟩
        simp only [decide_eq_true_eq] at hlo hhi
        change (1 <<< 521) - p521_n ≤ Nat.xor k0Scalar46 (1 <<< t) at hlo
        change Nat.xor k0Scalar46 (1 <<< t) < p521_n at hhi
        rw [hsh521, hsht] at hlo
        rw [hsht] at hhi
        refine ⟨hlo, hhi, ?_⟩
        cases hbt : k0Scalar46.testBit t
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at heq ⊢
          rwa [hsht] at heq
        · simp only [hbt, ↓reduceIte, decide_eq_true_eq] at heq ⊢
          rwa [hsht] at heq
      · exact checkShiftScalars46_mem rest h.2 t hmem

private lemma p521Shifts30_represents_46 (t : ℕ) (ht : t < 30) :
    2 ^ 521 - p521_n ≤ Nat.xor k0Scalar46 (2 ^ t) ∧
    Nat.xor k0Scalar46 (2 ^ t) < p521_n ∧
    (p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).1 < p521_p ∧
    (p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).2 < p521_p ∧
    ∃ hns : p521_affCurve.Nonsingular
        ((p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).1 : ZMod p521_p)
        ((p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).2 : ZMod p521_p),
      zmodSMul p521_n ((Nat.xor k0Scalar46 (2 ^ t) : ℕ) : ZMod p521_n) p521_G =
        WeierstrassCurve.Affine.Point.some
          ((p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).1 : ZMod p521_p)
          ((p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).2 : ZMod p521_p) hns := by
  obtain ⟨hlo, hhi, hsc_eq⟩ :=
    checkShiftScalars46_mem (List.range 30) p521ShiftScalars_ok_46 t (List.mem_range.mpr ht)
  obtain ⟨hx0, _, hns0, hpt0⟩ := p521Base30_represents_46
  obtain ⟨hxq, hyq, hnsq, hptq⟩ := p521Pows31_represents_46 t (by omega)
  have hadd_ok := checkShiftsList46_get 0 p521Pows31 p521Shifts30 t
    (by rw [p521Pows31_len_46]; omega) (by rw [p521Shifts30_len_46]; exact ht) p521Shifts30_ok_46
  simp only [zero_add] at hadd_ok
  cases hbt : k0Scalar46.testBit t
  · simp only [hbt, Bool.false_eq_true, ↓reduceIte] at hadd_ok hsc_eq
    obtain ⟨hxr, hyr, hnsr, hsum⟩ := affAdd46_sound hx0 hxq hns0 hnsq hadd_ok
    refine ⟨hlo, hhi, hxr, hyr, hnsr, ?_⟩
    rw [hsc_eq, Nat.cast_add, p521_zmodSMul_add, hpt0, hptq, hsum]
  · simp only [hbt, ↓reduceIte] at hadd_ok hsc_eq
    obtain ⟨_, hnsq_neg, hneg_q⟩ := affPoint_neg_nat_sub_46 hyq hnsq
    obtain ⟨hxr, hyr, hnsr, hsum⟩ := affAdd46_sound
      (P₁ := p521Base30_46)
      (P₂ := ((p521Pows31[t]'(by rw [p521Pows31_len_46]; omega)).1,
              p521_p - (p521Pows31[t]'(by rw [p521Pows31_len_46]; omega)).2))
      hx0 hxq hns0 hnsq_neg hadd_ok
    refine ⟨hlo, hhi, hxr, hyr, hnsr, ?_⟩
    have hsub_cast : ((Nat.xor k0Scalar46 (2 ^ t) : ℕ) : ZMod p521_n) =
        (k0Scalar46 : ZMod p521_n) - ((2 ^ t : ℕ) : ZMod p521_n) := by
      apply eq_sub_of_add_eq
      rw [← Nat.cast_add, hsc_eq]
    rw [hsub_cast, p521_zmodSMul_sub, sub_eq_add_neg, hpt0, hptq, hneg_q, hsum]

private lemma encodeP521Point_coord_of_some_46 {x : ZMod p521_n} {px py : ℕ}
    (hpx : px < p521_p) (hpy : py < p521_p)
    {hns : p521_affCurve.Nonsingular (px : ZMod p521_p) (py : ZMod p521_p)}
    (hpt : zmodSMul p521_n x p521_G =
      WeierstrassCurve.Affine.Point.some (px : ZMod p521_p) (py : ZMod p521_p) hns)
    (a : Fin 1043) (ha : 1 ≤ a.val) :
    encodeP521Point (zmodSMul p521_n x p521_G) a =
      if a.val - 1 < 521 then px.testBit (a.val - 1) else py.testBit (a.val - 522) := by
  unfold encodeP521Point
  rw [hpt]
  unfold encodeAffinePoint
  have ha0 : ¬(a.val = 0) := by omega
  simp only [ha0, ZMod.val_natCast_of_lt hpx, ZMod.val_natCast_of_lt hpy]
  by_cases hlt : a.val ≤ 521
  · have h1 : a.val - 1 < 521 := by omega
    simp only [hlt, h1, ↓reduceIte]
  · have h1 : ¬(a.val - 1 < 521) := by omega
    simp only [hlt, h1, ↓reduceIte]
    exact congrArg py.testBit (by omega)

private lemma land_pred_clears_one_bit_46 :
    ∀ x : ℕ, 0 < x → ∃ b : ℕ, x.testBit b = true ∧
      ∀ k : ℕ, (Nat.land x (Nat.sub x 1)).testBit k = (decide (k ≠ b) && x.testBit k) := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
      intro hx
      by_cases hodd : x % 2 = 1
      · refine ⟨0, ?_, fun k => ?_⟩
        · rw [Nat.testBit_zero]; exact decide_eq_true hodd
        · have hx1 : x - 1 = 2 * (x / 2) := by omega
          change (x &&& (x - 1)).testBit k = _
          rw [Nat.testBit_and]
          cases k with
          | zero =>
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
              rw [Nat.testBit_zero, Nat.testBit_zero, hx1, Nat.mul_mod_right]; simp
          | succ k' =>
              simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, decide_true, Bool.true_and]
              have heq : (x - 1).testBit (k' + 1) = x.testBit (k' + 1) := by
                rw [Nat.testBit_succ, Nat.testBit_succ, hx1, Nat.mul_div_right _ (by decide)]
              rw [heq, Bool.and_self]
      · have hdiv_pos : 0 < x / 2 := by omega
        obtain ⟨b', hb'_t, hb'_eq⟩ := ih (x / 2) (by omega) hdiv_pos
        refine ⟨b' + 1, ?_, fun k => ?_⟩
        · rw [Nat.testBit_succ]; exact hb'_t
        · change (x &&& (x - 1)).testBit k = _
          rw [Nat.testBit_and]
          cases k with
          | zero =>
              have h0 : x.testBit 0 = false := by rw [Nat.testBit_zero]; exact decide_eq_false hodd
              simp [h0]
          | succ k' =>
              have hdiv1 : (x - 1) / 2 = x / 2 - 1 := by omega
              rw [Nat.testBit_succ, Nat.testBit_succ, hdiv1]
              have hprev := hb'_eq k'
              change ((x / 2) &&& (x / 2 - 1)).testBit k' = _ at hprev
              rw [Nat.testBit_and] at hprev
              rw [hprev]
              have hne_iff : (k' + 1 ≠ b' + 1) ↔ (k' ≠ b') := by omega
              simp [hne_iff]

private lemma has3Bits46_sound {x : ℕ} (h : has3Bits46 x = true) :
    ∃ b₁ b₂ b₃ : ℕ, b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      x.testBit b₁ = true ∧ x.testBit b₂ = true ∧ x.testBit b₃ = true := by
  unfold has3Bits46 at h
  set y := Nat.land x (Nat.sub x 1)
  set z := Nat.land y (Nat.sub y 1)
  have hz_pos : 0 < z := by have := Nat.le_of_ble_eq_true h; change 1 ≤ z at this; omega
  have hy_pos : 0 < y := by
    by_contra hy0; have hy0' : y = 0 := by omega
    have : z = 0 := by simp [z, hy0']
    omega
  have hx_pos : 0 < x := by
    by_contra hx0; have hx0' : x = 0 := by omega
    have : y = 0 := by simp [y, hx0']
    omega
  obtain ⟨b₁, hb₁, hy_spec⟩ := land_pred_clears_one_bit_46 x hx_pos
  obtain ⟨b₂, hb₂, hz_spec⟩ := land_pred_clears_one_bit_46 y hy_pos
  have hz_ne0 : z ≠ 0 := by omega
  have hex3 : ∃ b₃, z.testBit b₃ = true := by
    by_contra hnone; push Not at hnone
    apply hz_ne0; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hnone k)
  obtain ⟨b₃, hb₃⟩ := hex3
  have hb₂_x : b₂ ≠ b₁ ∧ x.testBit b₂ = true := by
    have h1 := hy_spec b₂; change y.testBit b₂ = _ at h1; rw [hb₂] at h1
    simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  have hb₃_y : b₃ ≠ b₂ ∧ y.testBit b₃ = true := by
    have h1 := hz_spec b₃; change z.testBit b₃ = _ at h1; rw [hb₃] at h1
    simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  have hb₃_x : b₃ ≠ b₁ ∧ x.testBit b₃ = true := by
    have h1 := hy_spec b₃; change y.testBit b₃ = _ at h1; rw [hb₃_y.2] at h1
    simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  exact ⟨b₁, b₂, b₃, hb₂_x.1.symm, hb₃_x.1.symm, hb₃_y.1.symm, hb₁, hb₂_x.2, hb₃_x.2⟩

private lemma checkPairWith46_mem_46 (v : ℕ) :
    ∀ (L : List ℕ), checkPairWith46 v L = true → ∀ u ∈ L, has3Bits46 (Nat.xor v u) = true
  | [], _, _, hu => by simp at hu
  | x :: rest, h, u, hu => by
      unfold checkPairWith46 at h; simp only [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact h.1
      · exact checkPairWith46_mem_46 v rest h.2 u hmem

private lemma lookupTrie46_congr :
    ∀ (d k₁ k₂ : ℕ) (T : BucketTrie46),
      (∀ b < d, k₁.testBit b = k₂.testBit b) →
      lookupTrie46 d k₁ T = lookupTrie46 d k₂ T
  | 0, _, _, .leaf _, _ => rfl
  | 0, _, _, .node _ _, _ => rfl
  | _ + 1, _, _, .leaf _, _ => rfl
  | d + 1, k₁, k₂, .node L R, hbits => by
      unfold lookupTrie46
      rw [hbits d (by omega)]
      cases k₂.testBit d
      · exact lookupTrie46_congr d k₁ k₂ L (fun b hb => hbits b (by omega))
      · exact lookupTrie46_congr d k₁ k₂ R (fun b hb => hbits b (by omega))

private lemma insertAndCheckTrie46_spec (v : ℕ) :
    ∀ (d key : ℕ) (T : BucketTrie46),
      WfTrie46 d T →
      (insertAndCheckTrie46 v d key T).1 = true →
      WfTrie46 d (insertAndCheckTrie46 v d key T).2 ∧
      v ∈ lookupTrie46 d key (insertAndCheckTrie46 v d key T).2 ∧
      checkPairWith46 v (lookupTrie46 d key T) = true ∧
      (∀ (k' : ℕ) (u : ℕ), u ∈ lookupTrie46 d k' T →
        u ∈ lookupTrie46 d k' (insertAndCheckTrie46 v d key T).2)
  | 0, _, .leaf xs, _, hok => by
      simp only [insertAndCheckTrie46, lookupTrie46] at hok ⊢
      exact ⟨trivial, by simp, hok, fun _ _ hu => by simp [hu]⟩
  | 0, _, .node _ _, hwf, _ => False.elim hwf
  | _ + 1, _, .leaf _, hwf, _ => False.elim hwf
  | d + 1, key, .node L R, ⟨hwfL, hwfR⟩, hok => by
      unfold insertAndCheckTrie46 at hok ⊢
      cases hkd : key.testBit d
      · simp only [hkd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        obtain ⟨hwfL', hv_in, hchk, hmono⟩ := insertAndCheckTrie46_spec v d key L hwfL hok
        refine ⟨⟨hwfL', hwfR⟩, ?_, ?_, fun k' u hu => ?_⟩
        · simp only [lookupTrie46, hkd, Bool.false_eq_true, ↓reduceIte]; exact hv_in
        · simp only [lookupTrie46, hkd, Bool.false_eq_true, ↓reduceIte]; exact hchk
        · unfold lookupTrie46 at hu ⊢
          cases hk' : k'.testBit d
          · simp only [hk', Bool.false_eq_true, ↓reduceIte] at hu ⊢; exact hmono k' u hu
          · simp only [hk', ↓reduceIte] at hu ⊢; exact hu
      · simp only [hkd, ↓reduceIte] at hok ⊢
        obtain ⟨hwfR', hv_in, hchk, hmono⟩ := insertAndCheckTrie46_spec v d key R hwfR hok
        refine ⟨⟨hwfL, hwfR'⟩, ?_, ?_, fun k' u hu => ?_⟩
        · simp only [lookupTrie46, hkd, ↓reduceIte]; exact hv_in
        · simp only [lookupTrie46, hkd, ↓reduceIte]; exact hchk
        · unfold lookupTrie46 at hu ⊢
          cases hk' : k'.testBit d
          · simp only [hk', Bool.false_eq_true, ↓reduceIte] at hu ⊢; exact hu
          · simp only [hk', ↓reduceIte] at hu ⊢; exact hmono k' u hu

private lemma insertAllTrie46_sound (shift : ℕ) :
    ∀ (L : List ℕ) (T : BucketTrie46),
      WfTrie46 10 T →
      insertAllTrie46 shift L T = true →
      (∀ (u : ℕ), u ∈ lookupTrie46 10 (u >>> shift) T →
        ∀ (j : ℕ) (hj : j < L.length),
          (∀ b < 10, (L[j] >>> shift).testBit b = (u >>> shift).testBit b) →
          has3Bits46 (Nat.xor L[j] u) = true) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        (∀ b < 10, (L[j] >>> shift).testBit b = (L[i] >>> shift).testBit b) →
        has3Bits46 (Nat.xor L[i] L[j]) = true)
  | [], _, _, _ => ⟨fun _ _ _ hj => by simp at hj, fun _ _ hi => by simp at hi⟩
  | v :: rest, T, hwf, hok => by
      unfold insertAllTrie46 at hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hwf', hv_in, hchk, hmono⟩ :=
        insertAndCheckTrie46_spec v 10 (v >>> shift) T hwf hok.1
      obtain ⟨ih_prior, ih_pairs⟩ := insertAllTrie46_sound shift rest _ hwf' hok.2
      constructor
      · intro u hu j hj hbits
        cases j with
        | zero =>
            have hlu := lookupTrie46_congr 10 (v >>> shift) (u >>> shift) T hbits
            rw [← hlu] at hu
            exact checkPairWith46_mem_46 v _ hchk u hu
        | succ j' =>
            exact ih_prior u (hmono _ u hu) j' (by simp at hj; omega) hbits
      · intro i j hi hj hij hbits
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                have hsym := ih_prior v hv_in j' (by simp at hj; omega) hbits
                change has3Bits46 (_ ^^^ _) = true at hsym ⊢
                rw [Nat.xor_comm]; exact hsym
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                exact ih_pairs i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega) hbits

private lemma exists_xor_bit_of_not_forall_shift_46 {x y shift : ℕ}
    (h : ¬ ∀ b < 10, (y >>> shift).testBit b = (x >>> shift).testBit b) :
    ∃ b < 10, (Nat.xor x y).testBit (shift + b) = true := by
  push Not at h
  obtain ⟨b, hb10, hne⟩ := h
  refine ⟨b, hb10, ?_⟩
  change (x ^^^ y).testBit (shift + b) = true
  rw [Nat.testBit_xor]
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hne
  revert hne
  cases x.testBit (shift + b) <;> cases y.testBit (shift + b) <;> decide

private lemma coordDiffVecs30_pair_three_bits_lt_46 {i j : ℕ}
    (hi : i < coordDiffVecs30_46.length) (hj : j < coordDiffVecs30_46.length) (hij : i < j) :
    ∃ b₁ b₂ b₃ : ℕ, b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      (Nat.xor coordDiffVecs30_46[i] coordDiffVecs30_46[j]).testBit b₁ = true ∧
      (Nat.xor coordDiffVecs30_46[i] coordDiffVecs30_46[j]).testBit b₂ = true ∧
      (Nat.xor coordDiffVecs30_46[i] coordDiffVecs30_46[j]).testBit b₃ = true := by
  have htries := coordDiffVecs30_tries_ok_46
  unfold checkThreeTries30_46 at htries
  simp only [Bool.and_eq_true] at htries
  rcases htries with ⟨⟨h0, h10⟩, h20⟩
  by_cases heq0 : ∀ b < 10, (coordDiffVecs30_46[j] >>> 0).testBit b = (coordDiffVecs30_46[i] >>> 0).testBit b
  · exact has3Bits46_sound
      ((insertAllTrie46_sound 0 coordDiffVecs30_46 (emptyTrie46 10) (wf_emptyTrie46 10) h0).2 i j hi hj hij heq0)
  · by_cases heq10 : ∀ b < 10, (coordDiffVecs30_46[j] >>> 10).testBit b = (coordDiffVecs30_46[i] >>> 10).testBit b
    · exact has3Bits46_sound
        ((insertAllTrie46_sound 10 coordDiffVecs30_46 (emptyTrie46 10) (wf_emptyTrie46 10) h10).2 i j hi hj hij heq10)
    · by_cases heq20 : ∀ b < 10, (coordDiffVecs30_46[j] >>> 20).testBit b = (coordDiffVecs30_46[i] >>> 20).testBit b
      · exact has3Bits46_sound
          ((insertAllTrie46_sound 20 coordDiffVecs30_46 (emptyTrie46 10) (wf_emptyTrie46 10) h20).2 i j hi hj hij heq20)
      · obtain ⟨b₀, hb₀_lt, ht0⟩ := exists_xor_bit_of_not_forall_shift_46 heq0
        obtain ⟨b₁, hb₁_lt, ht10⟩ := exists_xor_bit_of_not_forall_shift_46 heq10
        obtain ⟨b₂, hb₂_lt, ht20⟩ := exists_xor_bit_of_not_forall_shift_46 heq20
        exact ⟨0 + b₀, 10 + b₁, 20 + b₂, by omega, by omega, by omega, ht0, ht10, ht20⟩

private lemma loop_diffVec_testBit_46 :
    ∀ (L : List ℕ) (b k₀ acc t : ℕ),
      acc < 2 ^ k₀ →
      (buildDiffVecLoop46 b L (2 ^ k₀) acc).testBit t =
        if t < k₀ then acc.testBit t
        else if h : t - k₀ < L.length then (L[t - k₀]).testBit b else false := by
  intro L b
  induction L with
  | nil =>
      intro k₀ acc t hacc
      unfold buildDiffVecLoop46
      by_cases hlt : t < k₀
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt2 : acc < 2 ^ t := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hlt2]; rfl
  | cons d rest ih =>
      intro k₀ acc t hacc
      unfold buildDiffVecLoop46
      have hmul : Nat.mul (2 ^ k₀) 2 = 2 ^ (k₀ + 1) := by change 2 ^ k₀ * 2 = 2 ^ (k₀ + 1); rw [pow_succ]
      rw [hmul]
      set acc' := if d.testBit b then Nat.add acc (2 ^ k₀) else acc
      have hacc' : acc' < 2 ^ (k₀ + 1) := by
        dsimp only [acc']; rw [pow_succ]; cases d.testBit b <;> simp <;> omega
      rw [ih (k₀ + 1) acc' t hacc']
      have hacc'_bit : ∀ r < k₀ + 1, acc'.testBit r = if r < k₀ then acc.testBit r else d.testBit b := by
        intro r hr
        dsimp only [acc']
        by_cases hrk : r < k₀
        · simp only [hrk, ↓reduceIte]
          cases d.testBit b
          · rfl
          · simp only [↓reduceIte]
            change (acc + 2 ^ k₀).testBit r = acc.testBit r
            have hdvd : 2 ^ (r + 1) ∣ 2 ^ k₀ := Nat.pow_dvd_pow 2 (by omega)
            rcases hdvd with ⟨q, hq⟩
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hq, pow_succ]
            have heq : acc + 2 ^ r * 2 * q = acc + (2 * q) * 2 ^ r := by ring
            rw [heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.add_mul_mod_self_left]
        · have hr_eq : r = k₀ := by omega
          subst hr_eq; simp only [lt_self_iff_false, ↓reduceIte]
          cases d.testBit b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hacc]; rfl
          · simp only [↓reduceIte]
            change (acc + 2 ^ r).testBit r = true
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos r),
              Nat.div_eq_of_lt hacc]; rfl
      by_cases htk : t < k₀
      · have htk1 : t < k₀ + 1 := by omega
        simp only [htk, htk1, ↓reduceIte, hacc'_bit t htk1]
      · by_cases hteq : t = k₀
        · subst hteq
          have hlt1 : t < t + 1 := by omega
          simp only [lt_self_iff_false, ↓reduceIte, hlt1, hacc'_bit t hlt1, Nat.sub_self,
            List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
        · have hnt1 : ¬(t < k₀ + 1) := by omega
          simp only [htk, hnt1, ↓reduceIte]
          have hsub : t - k₀ = (t - (k₀ + 1)) + 1 := by omega
          rw [hsub]
          by_cases hltR : t - (k₀ + 1) < rest.length <;> simp [hltR]

private lemma coordDiffVecs30_testBit_46 (a : Fin 1043) (ha : 1 ≤ a.val) (t : ℕ) :
    (coordDiffVecs30_46[a.val - 1]'(by simp [coordDiffVecs30_46]; omega)).testBit t =
      if t < 30 then
        xor (encodeP521Point (zmodSMul p521_n (k0Scalar46 : ZMod p521_n) p521_G) a)
            (encodeP521Point (zmodSMul p521_n ((Nat.xor k0Scalar46 (2 ^ t) : ℕ) : ZMod p521_n) p521_G) a)
      else false := by
  have hget : coordDiffVecs30_46[a.val - 1]'(by simp [coordDiffVecs30_46]; omega) =
      buildDiffVecFromPairs46 (p521Shifts30.map fun p => Nat.xor p521Base30_46.1 p.1)
        (p521Shifts30.map fun p => Nat.xor p521Base30_46.2 p.2) (a.val - 1) := by
    simp [coordDiffVecs30_46]
  rw [hget]
  unfold buildDiffVecFromPairs46
  obtain ⟨hx0, hy0, _, hpt0⟩ := p521Base30_represents_46
  by_cases h521 : a.val - 1 < 521
  · simp only [h521, ↓reduceIte]
    have hbit := loop_diffVec_testBit_46
      (p521Shifts30.map fun p => Nat.xor p521Base30_46.1 p.1) (a.val - 1) 0 0 t (by decide)
    simp only [Nat.pow_zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map,
      p521Shifts30_len_46] at hbit
    rw [hbit]
    by_cases ht : t < 30
    · simp only [ht, ↓reduceDIte, ↓reduceIte, List.getElem_map]
      obtain ⟨_, _, hxt, hyt, _, hptt⟩ := p521Shifts30_represents_46 t ht
      rw [encodeP521Point_coord_of_some_46 hx0 hy0 hpt0 a ha,
          encodeP521Point_coord_of_some_46 hxt hyt hptt a ha]
      simp only [h521, ↓reduceIte]
      change (p521Base30_46.1 ^^^ (p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).1).testBit (a.val - 1) = _
      rw [Nat.testBit_xor]
    · simp [ht]
  · simp only [h521, ↓reduceIte]
    have hbit := loop_diffVec_testBit_46
      (p521Shifts30.map fun p => Nat.xor p521Base30_46.2 p.2) (a.val - 1 - 521) 0 0 t (by decide)
    simp only [Nat.pow_zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map,
      p521Shifts30_len_46] at hbit
    rw [hbit]
    by_cases ht : t < 30
    · simp only [ht, ↓reduceDIte, ↓reduceIte, List.getElem_map]
      obtain ⟨_, _, hxt, hyt, _, hptt⟩ := p521Shifts30_represents_46 t ht
      rw [encodeP521Point_coord_of_some_46 hx0 hy0 hpt0 a ha,
          encodeP521Point_coord_of_some_46 hxt hyt hptt a ha]
      simp only [h521, ↓reduceIte, show a.val - 1 - 521 = a.val - 522 by omega]
      change (p521Base30_46.2 ^^^ (p521Shifts30[t]'(by rw [p521Shifts30_len_46]; exact ht)).2).testBit (a.val - 522) = _
      rw [Nat.testBit_xor]
    · simp [ht]

/-- **30-Shift Difference-Mask Refutation on Literal `NIST P-521` (`p521_exact_no_pair_xor_coord2_nonzero`):**
For EVERY pair of distinct output bits `j₁ ≠ j₂ : Fin 521`, EVERY pair of coordinate inputs
`a, b : Fin 1043` (`1 ≤ a.val, 1 ≤ b.val`), and EVERY constant `c : Bool`, there exists a valid
nonzero scalar `k ∈ [2^521 - p521_n, p521_n)` where `k.testBit j₁ ⊕ k.testBit j₂ ≠ c ⊕ x_a ⊕ x_b`! -/
theorem p521_exact_no_pair_xor_coord2_nonzero (j₁ j₂ : Fin 521) (hne : j₁ ≠ j₂)
    (a b : Fin 1043) (ha : 1 ≤ a.val) (hb : 1 ≤ b.val) (c : Bool) :
    ∃ k : ℕ, 2 ^ 521 - p521_n ≤ k ∧ k < p521_n ∧
      xor (k.testBit j₁.val) (k.testBit j₂.val) ≠
        xor c (xor (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G) a)
                   (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G) b)) := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨k, hlo, hhi, h1, h2⟩ := p521_exact_all4_output_pair j₁ j₂ hne false (!c)
    refine ⟨k, hlo, hhi, ?_⟩
    rw [h1, h2, Bool.xor_self, Bool.xor_false, Bool.false_xor]
    cases c <;> decide
  · have hlen : coordDiffVecs30_46.length = 1042 := by simp [coordDiffVecs30_46]
    have h3 : ∃ b₁ b₂ b₃ : ℕ, b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
        (Nat.xor (coordDiffVecs30_46[a.val - 1]'(by omega))
          (coordDiffVecs30_46[b.val - 1]'(by omega))).testBit b₁ = true ∧
        (Nat.xor (coordDiffVecs30_46[a.val - 1]'(by omega))
          (coordDiffVecs30_46[b.val - 1]'(by omega))).testBit b₂ = true ∧
        (Nat.xor (coordDiffVecs30_46[a.val - 1]'(by omega))
          (coordDiffVecs30_46[b.val - 1]'(by omega))).testBit b₃ = true := by
      have hne_idx : a.val - 1 ≠ b.val - 1 := fun h => hab (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact coordDiffVecs30_pair_three_bits_lt_46 (by omega) (by omega) hlt
      · obtain ⟨b₁, b₂, b₃, h12, h13, h23, ht1, ht2, ht3⟩ :=
          coordDiffVecs30_pair_three_bits_lt_46 (i := b.val - 1) (j := a.val - 1) (by omega) (by omega) hgt
        have hcomm : Nat.xor (coordDiffVecs30_46[a.val - 1]'(by omega)) (coordDiffVecs30_46[b.val - 1]'(by omega)) =
            Nat.xor (coordDiffVecs30_46[b.val - 1]'(by omega)) (coordDiffVecs30_46[a.val - 1]'(by omega)) :=
          Nat.xor_comm _ _
        rw [← hcomm] at ht1 ht2 ht3
        exact ⟨b₁, b₂, b₃, h12, h13, h23, ht1, ht2, ht3⟩
    obtain ⟨b₁, b₂, b₃, h12, h13, h23, ht1, ht2, ht3⟩ := h3
    have hpick : ∃ t : ℕ, t ≠ j₁.val ∧ t ≠ j₂.val ∧
        (Nat.xor (coordDiffVecs30_46[a.val - 1]'(by omega))
          (coordDiffVecs30_46[b.val - 1]'(by omega))).testBit t = true := by
      by_cases h1 : b₁ ≠ j₁.val ∧ b₁ ≠ j₂.val
      · exact ⟨b₁, h1.1, h1.2, ht1⟩
      · by_cases h2 : b₂ ≠ j₁.val ∧ b₂ ≠ j₂.val
        · exact ⟨b₂, h2.1, h2.2, ht2⟩
        · exact ⟨b₃, by omega, by omega, ht3⟩
    obtain ⟨t, htj1, htj2, hbt⟩ := hpick
    change ((coordDiffVecs30_46[a.val - 1]'(by omega)) ^^^
      (coordDiffVecs30_46[b.val - 1]'(by omega))).testBit t = true at hbt
    rw [Nat.testBit_xor, coordDiffVecs30_testBit_46 a ha t, coordDiffVecs30_testBit_46 b hb t] at hbt
    by_cases ht30 : t < 30
    · simp only [ht30, ↓reduceIte] at hbt
      have hk0_lo : 2 ^ 521 - p521_n ≤ k0Scalar46 := by decide
      have hk0_hi : k0Scalar46 < p521_n := by decide
      obtain ⟨hkt_lo, hkt_hi, _, _, _, _⟩ := p521Shifts30_represents_46 t ht30
      have hbit_eq : ∀ j : Fin 521, t ≠ j.val →
          (Nat.xor k0Scalar46 (2 ^ t)).testBit j.val = k0Scalar46.testBit j.val := by
        intro j htj
        change (k0Scalar46 ^^^ 2 ^ t).testBit j.val = k0Scalar46.testBit j.val
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        simp [htj]
      by_cases h0 : xor (k0Scalar46.testBit j₁.val) (k0Scalar46.testBit j₂.val) ≠
          xor c (xor (encodeP521Point (zmodSMul p521_n (k0Scalar46 : ZMod p521_n) p521_G) a)
                     (encodeP521Point (zmodSMul p521_n (k0Scalar46 : ZMod p521_n) p521_G) b))
      · exact ⟨k0Scalar46, hk0_lo, hk0_hi, h0⟩
      · push Not at h0
        refine ⟨Nat.xor k0Scalar46 (2 ^ t), hkt_lo, hkt_hi, ?_⟩
        rw [hbit_eq j₁ htj1, hbit_eq j₂ htj2, h0]
        intro heq
        have hx_eq := bool_xor_inj heq
        revert hx_eq hbt
        generalize encodeP521Point (zmodSMul p521_n (k0Scalar46 : ZMod p521_n) p521_G) a = a0
        generalize encodeP521Point (zmodSMul p521_n (k0Scalar46 : ZMod p521_n) p521_G) b = b0
        generalize encodeP521Point (zmodSMul p521_n ((Nat.xor k0Scalar46 (2 ^ t) : ℕ) : ZMod p521_n) p521_G) a = at1
        generalize encodeP521Point (zmodSMul p521_n ((Nat.xor k0Scalar46 (2 ^ t) : ℕ) : ZMod p521_n) p521_G) b = bt1
        cases a0 <;> cases b0 <;> cases at1 <;> cases bt1 <;> decide
    · simp [ht30] at hbt

/-! #### Unrestricted Full-`B₂` `I₂`-Bottleneck & Leaf-Injection Structural Engine (`1,041 ≤ C.size`) -/

private lemma p521_exact_b2_lmix_child_forbidden {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (v : Fin s) (j : Fin 521) (a : Fin 1043) (ha1 : 1 ≤ a.val) (c : Bool)
    (hev : ∀ x : ZMod p521_n, x ≠ 0 →
      Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j =
        xor c (xor (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v))
                   (encodeP521Point (zmodSMul p521_n x p521_G) a))) :
    (∀ (b d : Fin 1043), 1 ≤ b.val → 1 ≤ d.val → b ≠ d →
      isEssentialB2Op (P.lines v).op = true →
      (P.lines v).left = .input b → (P.lines v).right = .input d → False) ∧
    (isAndTypeB2Op (P.lines v).op = true →
      ∀ (b : Fin 1043), 1 ≤ b.val →
        ((P.lines v).left = .input b ∨ (P.lines v).right = .input b) → False) := by
  have hne_self : ∀ t : Bool, (!t) ≠ t := by intro t; cases t <;> decide
  let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
  have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
  constructor
  · intro b d hb1 hd1 hbd _ hl hr
    let b' : Fin 1042 := ⟨b.val - 1, by omega⟩
    let d' : Fin 1042 := ⟨d.val - 1, by omega⟩
    have hbd' : b' ≠ d' := fun h => hbd (Fin.ext (by have := congrArg Fin.val h; dsimp [b', d'] at this; omega))
    have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 1043) = b := Fin.ext (by dsimp [b']; omega)
    have hd_eq : (⟨d'.val + 1, by omega⟩ : Fin 1043) = d := Fin.ext (by dsimp [d']; omega)
    let target : Bool := xor c (xor ((P.lines v).op false false) false)
    by_cases hab : a' = b'
    · have had' : a' ≠ d' := by rw [hab]; exact hbd'
      have hab_orig : a = b := by rw [← ha_eq, ← hb_eq]; exact Fin.ext (by simp [hab])
      obtain ⟨k, hlo, hhi, hkj, hxa, hxd⟩ := p521_exact_all_octants j a' d' had' (!target) false false
      rw [ha_eq] at hxa; rw [hd_eq] at hxd
      have hxb : encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G) b = false := by
        rw [← hab_orig]; exact hxa
      have he := hev (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi)
      rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input,
        hxb, hxd, hxa, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at he
      exact hne_self target he
    · by_cases had : a' = d'
      · have had_orig : a = d := by rw [← ha_eq, ← hd_eq]; exact Fin.ext (by simp [had])
        obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ := p521_exact_all_octants j a' b' hab (!target) false false
        rw [ha_eq] at hxa; rw [hb_eq] at hxb
        have hxd : encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G) d = false := by
          rw [← had_orig]; exact hxa
        have he := hev (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi)
        rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input,
          hxb, hxd, hxa, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at he
        exact hne_self target he
      · obtain ⟨k, hlo, hhi, hkj, hxa, hxb, hxd⟩ :=
          p521_exact_all16_output_triple_coord j a' b' d' hab had hbd' (!target) false false false
        rw [ha_eq] at hxa; rw [hb_eq] at hxb; rw [hd_eq] at hxd
        have he := hev (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi)
        rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input,
          hxb, hxd, hxa, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at he
        exact hne_self target he
  · intro hand b hb1 hlr
    let b' : Fin 1042 := ⟨b.val - 1, by omega⟩
    have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 1043) = b := Fin.ext (by dsimp [b']; omega)
    obtain ⟨cLv, cRv, majv, hminv⟩ := andType_unique_minority_p6 hand
    have hex_cb : ∃ cb : Bool, ∀ xb : Fin 1043 → Bool, xb b = cb → P.trace xb (.gate v) = majv := by
      rcases hlr with hl | hr
      · refine ⟨cLv, fun xb hxb => ?_⟩
        rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, hxb]
        exact andType_ctrl_left_p6 hminv _
      · refine ⟨cRv, fun xb hxb => ?_⟩
        rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, hxb]
        exact andType_ctrl_right_p6 hminv _
    obtain ⟨cb, hcb⟩ := hex_cb
    by_cases hab : a' = b'
    · have hab_orig : a = b := by rw [← ha_eq, ← hb_eq]; exact Fin.ext (by simp [hab])
      let d' : Fin 1042 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have had' : a' ≠ d' := by
        intro h; have hv := congrArg Fin.val h; by_cases h0 : a'.val = 0 <;> simp [d', h0] at hv
      let target := xor c (xor majv cb)
      obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ := p521_exact_all_octants j a' d' had' (!target) cb false
      rw [ha_eq] at hxa
      have hxb : encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G) b = cb := by
        rw [← hab_orig]; exact hxa
      have he := hev (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi)
      rw [hcb _ hxb, hxa, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at he
      exact hne_self target he
    · let target := xor c (xor majv false)
      obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ := p521_exact_all_octants j a' b' hab (!target) false cb
      rw [ha_eq] at hxa; rw [hb_eq] at hxb
      have he := hev (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi)
      rw [hcb _ hxb, hxa, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at he
      exact hne_self target he

private lemma essential_surjective_46 {op : B2Op} (hess : isEssentialB2Op op = true) (y : Bool) :
    ∃ a b : Bool, op a b = y := by
  rcases (isEssentialB2Op_iff_linear_or_andType op).mp hess with hlin | hand
  · obtain ⟨c, hc⟩ := linear_eq_xor_const hlin
    exact ⟨false, xor c y, by rw [hc]; cases c <;> cases y <;> rfl⟩
  · obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    by_cases hy : y = maj
    · subst hy; exact ⟨cL, cR, andType_ctrl_left_p6 hmin cR⟩
    · have hy' : y = !maj := bool_eq_not_of_ne_46 hy
      subst hy'; exact ⟨!cL, !cR, (hmin (!cL) (!cR)).mpr ⟨rfl, rfl⟩⟩

private lemma star_leaf_injection_card_46 {α : Type*} [DecidableEq α]
    (E : Finset α) (fL fR : α → α)
    (hneq : ∀ u ∈ E, fL u ≠ fR u)
    (hno_two_deg2 : ∀ u ∈ E,
      ¬ (2 ≤ (E.filter fun w => fL w = fL u ∨ fR w = fL u).card ∧
         2 ≤ (E.filter fun w => fL w = fR u ∨ fR w = fR u).card)) :
    E.card + (if E.Nonempty then 1 else 0) ≤
      (E.biUnion fun u => ({fL u, fR u} : Finset α)).card := by
  classical
  let V : Finset α := E.biUnion fun u => {fL u, fR u}
  change E.card + (if E.Nonempty then 1 else 0) ≤ V.card
  let deg : α → ℕ := fun z => (E.filter fun w => fL w = z ∨ fR w = z).card
  let V₁ : Finset α := V.filter fun z => deg z = 1
  have hmem_deg_pos : ∀ u ∈ E, 1 ≤ deg (fL u) ∧ 1 ≤ deg (fR u) := fun u hu =>
    ⟨Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, Or.inl rfl⟩⟩,
     Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, Or.inr rfl⟩⟩⟩
  have hex_leaf : ∀ u ∈ E, ∃ z ∈ V₁, fL u = z ∨ fR u = z := by
    intro u hu
    have hpos := hmem_deg_pos u hu
    have hnot2 := hno_two_deg2 u hu
    change ¬ (2 ≤ deg (fL u) ∧ 2 ≤ deg (fR u)) at hnot2
    by_cases hL1 : deg (fL u) = 1
    · exact ⟨fL u, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩, hL1⟩, Or.inl rfl⟩
    · have hL2 : 2 ≤ deg (fL u) := by omega
      have hR1 : deg (fR u) = 1 := by
        by_contra hRne; exact hnot2 ⟨hL2, by omega⟩
      exact ⟨fR u, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩, hR1⟩, Or.inr rfl⟩
  have hE_le_V1 : E.card ≤ V₁.card := by
    choose leaf hleaf using hex_leaf
    have hinj : ∀ u₁ (hu₁ : u₁ ∈ E) u₂ (hu₂ : u₂ ∈ E),
        leaf u₁ hu₁ = leaf u₂ hu₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      set z := leaf u₁ hu₁
      have hz1 : deg z = 1 := (Finset.mem_filter.mp (hleaf u₁ hu₁).1).2
      have hm1 : u₁ ∈ E.filter fun w => fL w = z ∨ fR w = z :=
        Finset.mem_filter.mpr ⟨hu₁, (hleaf u₁ hu₁).2⟩
      have hm2 : u₂ ∈ E.filter fun w => fL w = z ∨ fR w = z :=
        Finset.mem_filter.mpr ⟨hu₂, by have h2 := (hleaf u₂ hu₂).2; rw [← heq] at h2; exact h2⟩
      exact Finset.card_le_one_iff.mp (le_of_eq hz1) hm1 hm2
    exact Finset.card_le_card_of_injOn (fun u => if hu : u ∈ E then leaf u hu else u)
      (fun u hu => by
        have hu' : u ∈ E := Finset.mem_coe.mp hu
        simp only [hu', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hleaf u hu').1)
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have hu₁' : u₁ ∈ E := Finset.mem_coe.mp hu₁
        have hu₂' : u₂ ∈ E := Finset.mem_coe.mp hu₂
        simp only [hu₁', hu₂', ↓reduceDIte] at heq
        exact hinj u₁ hu₁' u₂ hu₂' heq)
  by_cases hne : E.Nonempty
  · simp only [hne, ↓reduceIte]
    have hV1_le : V₁.card ≤ V.card := Finset.card_le_card (Finset.filter_subset _ _)
    by_cases hlt : V₁.card < V.card
    · omega
    · have hEq_set : V₁ = V := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hdeg_all1 : ∀ z ∈ V, deg z = 1 := fun z hz => by
        rw [← hEq_set] at hz; exact (Finset.mem_filter.mp hz).2
      have hsum_V : ∑ z ∈ V, deg z = V.card := by
        calc ∑ z ∈ V, deg z = ∑ _z ∈ V, 1 := Finset.sum_congr rfl hdeg_all1
          _ = V.card := by simp
      have hsum_double : ∑ z ∈ V, deg z = 2 * E.card := by
        have hstep : ∀ z ∈ V, deg z = ∑ u ∈ E, (if fL u = z ∨ fR u = z then 1 else 0) :=
          fun z _ => Finset.card_filter _ _
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        have hper : ∀ u ∈ E, (∑ z ∈ V, if fL u = z ∨ fR u = z then 1 else 0) = 2 := by
          intro u hu
          have hsub : ({fL u, fR u} : Finset α) ⊆ V := fun z hz => Finset.mem_biUnion.mpr ⟨u, hu, hz⟩
          have hflt : V.filter (fun z => fL u = z ∨ fR u = z) = {fL u, fR u} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ => h.imp Eq.symm Eq.symm,
              fun h => ⟨hsub (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact h), h.imp Eq.symm Eq.symm⟩⟩
          rw [← Finset.card_filter, hflt, Finset.card_pair (hneq u hu)]
        rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
      have hEpos : 1 ≤ E.card := Finset.card_pos.mpr hne
      omega
  · simp only [hne, ↓reduceIte]
    have hE0 : E.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega

private lemma b2_exact_i1a_partner_isolated_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j))
    (leftChild rightChild : Fin s → Fin s)
    (A_out I_1A : Finset (Fin s))
    (hAout_def : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u)
    (hI1A_input_ctrl : ∀ v ∈ I_1A, ∃ (a : Fin 1043) (ca cv : Bool),
      1 ≤ a.val ∧
      gateDirectInputsP6 P v = {a} ∧
      ∀ x : ZMod p521_n,
        encodeP521Point (zmodSMul p521_n x p521_G) a = ca →
        P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v) = cv) :
    ∀ u₁ ∈ A_out, ∀ v z : Fin s,
      ((leftChild u₁ = v ∧ rightChild u₁ = z) ∨ (leftChild u₁ = z ∧ rightChild u₁ = v)) →
      v ∈ I_1A →
      ∀ u₂ ∈ A_out, u₂ ≠ u₁ → leftChild u₂ ≠ z ∧ rightChild u₂ ≠ z := by
  intro u₁ hu₁ v z hvz hvI1A u₂ hu₂ hne_u
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₁) with ⟨hu₁O, _⟩
  rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₂) with ⟨hu₂O, hand₂⟩
  rcases Finset.mem_image.mp hu₂O with ⟨j₂, _, rfl⟩
  have hjne : j₁ ≠ j₂ := fun h => hne_u (congrArg gOut h.symm)
  obtain ⟨hL1, hR1, _⟩ := hAout_children_gates (gOut j₁) hu₁
  obtain ⟨hL2, hR2, _⟩ := hAout_children_gates (gOut j₂) hu₂
  obtain ⟨cL2, cR2, maj2, hmin2⟩ := andType_unique_minority_p6 hand₂
  let majOut2 := xor (neg j₂) maj2
  obtain ⟨a, ca, cv, ha1, _, hv_ctrl⟩ := hI1A_input_ctrl v hvI1A
  let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
  have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
  have hz_det : ∃ fz : Bool → Bool, ∀ x : ZMod p521_n, x ≠ 0 →
      encodeP521Point (zmodSMul p521_n x p521_G) a = ca →
      Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j₁ =
        fz (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z)) := by
    rcases hvz with ⟨hLv, hRz⟩ | ⟨hLz, hRv⟩
    · refine ⟨fun bz => xor (neg j₁) ((P.lines (gOut j₁)).op cv bz), fun x hx hxa => ?_⟩
      have htr := htrace_out x hx j₁
      rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1, hLv, hRz, hv_ctrl x hxa] at htr
      exact (bool_xor_eq_iff (neg j₁) _ _).mp htr.symm
    · refine ⟨fun bz => xor (neg j₁) ((P.lines (gOut j₁)).op bz cv), fun x hx hxa => ?_⟩
      have htr := htrace_out x hx j₁
      rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1, hLz, hRv, hv_ctrl x hxa] at htr
      exact (bool_xor_eq_iff (neg j₁) _ _).mp htr.symm
  obtain ⟨fz, hfz⟩ := hz_det
  constructor
  · intro hL2z
    obtain ⟨k, hlo, hhi, hk1, hk2, hxa⟩ :=
      p521_exact_all8_pair_output_coord j₁ j₂ hjne a' (!(fz (!cL2))) (!majOut2) ca
    rw [ha_eq] at hxa
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have htr2 := htrace_out (k : ZMod p521_n) hne0 j₂
    rw [B2Program.trace_gate, P.eval_eq_lines, hL2, hR2, hL2z,
      exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₂, hk2] at htr2
    have htr2' : (P.lines (gOut j₂)).op
        (P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate z))
        (P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate (rightChild (gOut j₂)))) = !maj2 := by
      rw [htr2]; dsimp only [majOut2]; cases neg j₂ <;> cases maj2 <;> rfl
    have hzv : P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate z) = !cL2 :=
      ((hmin2 _ _).mp htr2').1
    have h1 := hfz (k : ZMod p521_n) hne0 hxa
    rw [hzv, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₁, hk1] at h1
    cases fz (!cL2) <;> simp at h1
  · intro hR2z
    obtain ⟨k, hlo, hhi, hk1, hk2, hxa⟩ :=
      p521_exact_all8_pair_output_coord j₁ j₂ hjne a' (!(fz (!cR2))) (!majOut2) ca
    rw [ha_eq] at hxa
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have htr2 := htrace_out (k : ZMod p521_n) hne0 j₂
    rw [B2Program.trace_gate, P.eval_eq_lines, hL2, hR2, hR2z,
      exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₂, hk2] at htr2
    have htr2' : (P.lines (gOut j₂)).op
        (P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate (leftChild (gOut j₂))))
        (P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate z)) = !maj2 := by
      rw [htr2]; dsimp only [majOut2]; cases neg j₂ <;> cases maj2 <;> rfl
    have hzv : P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate z) = !cR2 :=
      ((hmin2 _ _).mp htr2').2
    have h1 := hfz (k : ZMod p521_n) hne0 hxa
    rw [hzv, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₁, hk1] at h1
    cases fz (!cR2) <;> simp at h1

private lemma b2_exact_ann_star_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j))
    (leftChild rightChild : Fin s → Fin s)
    (A_out I_1A : Finset (Fin s))
    (hAout_def : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u) :
    let A_NN : Finset (Fin s) := A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A
    let P_NN : Finset (Fin s) := A_NN.biUnion fun u => {leftChild u, rightChild u}
    A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ P_NN.card := by
  classical
  intro A_NN P_NN
  have hANN_no_dup_edge : ∀ u₁ ∈ A_NN, ∀ u₂ ∈ A_NN, u₁ ≠ u₂ →
      ¬ ((leftChild u₁ = leftChild u₂ ∧ rightChild u₁ = rightChild u₂) ∨
         (leftChild u₁ = rightChild u₂ ∧ rightChild u₁ = leftChild u₂)) := by
    intro u₁ hu₁ u₂ hu₂ hne hsame
    have hu₁A := (Finset.mem_filter.mp hu₁).1
    have hu₂A := (Finset.mem_filter.mp hu₂).1
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₁A) with ⟨hu₁O, hand₁⟩
    rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₂A) with ⟨hu₂O, _⟩
    rcases Finset.mem_image.mp hu₂O with ⟨j₂, _, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg gOut h)
    obtain ⟨hL1, hR1, _⟩ := hAout_children_gates (gOut j₁) hu₁A
    obtain ⟨hL2, hR2, _⟩ := hAout_children_gates (gOut j₂) hu₂A
    obtain ⟨cL1, cR1, maj1, hmin1⟩ := andType_unique_minority_p6 hand₁
    let majOut1 := xor (neg j₁) maj1
    let forced2 : Bool := xor (neg j₂) (
      if leftChild (gOut j₁) = leftChild (gOut j₂) then
        (P.lines (gOut j₂)).op (!cL1) (!cR1)
      else
        (P.lines (gOut j₂)).op (!cR1) (!cL1))
    obtain ⟨k, hlo, hhi, hk1, hk2⟩ := p521_exact_all4_output_pair j₁ j₂ hjne (!majOut1) (!forced2)
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have htr1 := htrace_out (k : ZMod p521_n) hne0 j₁
    rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1,
      exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₁, hk1] at htr1
    have htr1' : (P.lines (gOut j₁)).op
        (P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate (leftChild (gOut j₁))))
        (P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate (rightChild (gOut j₁)))) = !maj1 := by
      rw [htr1]; dsimp only [majOut1]; cases neg j₁ <;> cases maj1 <;> rfl
    have hvals := (hmin1 _ _).mp htr1'
    have htr2 := htrace_out (k : ZMod p521_n) hne0 j₂
    rw [B2Program.trace_gate, P.eval_eq_lines, hL2, hR2,
      exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₂, hk2] at htr2
    rcases hsame with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
    · rw [← hLL, ← hRR, hvals.1, hvals.2] at htr2
      dsimp only [forced2] at htr2; simp only [hLL, ↓reduceIte] at htr2
      cases neg j₂ <;> cases (P.lines (gOut j₂)).op (!cL1) (!cR1) <;> simp at htr2
    · have hneqLL : leftChild (gOut j₁) ≠ leftChild (gOut j₂) := by
        rw [hLR]; exact (hAout_children_gates (gOut j₂) hu₂A).2.2.symm
      rw [← hRL, ← hLR, hvals.1, hvals.2] at htr2
      dsimp only [forced2] at htr2; simp only [hneqLL, ↓reduceIte] at htr2
      cases neg j₂ <;> cases (P.lines (gOut j₂)).op (!cR1) (!cL1) <;> simp at htr2
  have hANN_no_two_deg2 : ∀ u ∈ A_NN,
      ¬ (2 ≤ (A_NN.filter fun w => leftChild w = leftChild u ∨ rightChild w = leftChild u).card ∧
         2 ≤ (A_NN.filter fun w => leftChild w = rightChild u ∨ rightChild w = rightChild u).card) := by
    intro u hu ⟨hdL, hdR⟩
    have huA := (Finset.mem_filter.mp hu).1
    rcases Finset.mem_filter.mp (hAout_def ▸ huA) with ⟨huO, hand⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    obtain ⟨hL, hR, hLR_ne⟩ := hAout_children_gates (gOut j) huA
    obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    let majOut := xor (neg j) maj
    have hex1 : ∃ u₁ ∈ A_NN, u₁ ≠ gOut j ∧ (leftChild u₁ = leftChild (gOut j) ∨ rightChild u₁ = leftChild (gOut j)) := by
      have hpos : 0 < ((A_NN.filter fun w => leftChild w = leftChild (gOut j) ∨ rightChild w = leftChild (gOut j)).erase (gOut j)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, Or.inl rfl⟩)]; omega
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_filter] at hu₁
      exact ⟨u₁, hu₁.2.1, hu₁.1, hu₁.2.2⟩
    have hex3 : ∃ u₃ ∈ A_NN, u₃ ≠ gOut j ∧ (leftChild u₃ = rightChild (gOut j) ∨ rightChild u₃ = rightChild (gOut j)) := by
      have hpos : 0 < ((A_NN.filter fun w => leftChild w = rightChild (gOut j) ∨ rightChild w = rightChild (gOut j)).erase (gOut j)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, Or.inr rfl⟩)]; omega
      obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_filter] at hu₃
      exact ⟨u₃, hu₃.2.1, hu₃.1, hu₃.2.2⟩
    obtain ⟨u₁, hu₁, hu₁_ne, hu₁_read⟩ := hex1
    obtain ⟨u₃, hu₃, hu₃_ne, hu₃_read⟩ := hex3
    have hu13_ne : u₁ ≠ u₃ := by
      rintro rfl
      apply hANN_no_dup_edge u₁ hu₁ (gOut j) hu hu₁_ne
      rcases hu₁_read with h1 | h1 <;> rcases hu₃_read with h3 | h3
      · exfalso; exact hLR_ne (h1.symm.trans h3)
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h3, h1⟩
      · exfalso; exact hLR_ne (h1.symm.trans h3)
    have hu₁A := (Finset.mem_filter.mp hu₁).1
    have hu₃A := (Finset.mem_filter.mp hu₃).1
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₁A) with ⟨hu₁O, _⟩
    rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₃A) with ⟨hu₃O, _⟩
    rcases Finset.mem_image.mp hu₃O with ⟨j₃, _, rfl⟩
    have hj1j : j₁ ≠ j := fun h => hu₁_ne (congrArg gOut h)
    have hj3j : j₃ ≠ j := fun h => hu₃_ne (congrArg gOut h)
    have hj13 : j₁ ≠ j₃ := fun h => hu13_ne (congrArg gOut h)
    have hsame_ctrl : ∀ (j' : Fin 521), j' ≠ j → gOut j' ∈ A_out →
        ∀ (z : Fin s) (cz : Bool),
        (∀ x : ZMod p521_n, x ≠ 0 →
          P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z) = cz →
          Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j = majOut) →
        (leftChild (gOut j') = z ∨ rightChild (gOut j') = z) →
        ∃ m' : Bool, ∀ x : ZMod p521_n, x ≠ 0 →
          Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j' = !m' →
          P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z) = !cz := by
      intro j' hj' hu' z cz hctrl_j hread
      have hand' := (Finset.mem_filter.mp (hAout_def ▸ hu')).2
      obtain ⟨hL', hR', _⟩ := hAout_children_gates (gOut j') hu'
      obtain ⟨cL', cR', maj', hmin'⟩ := andType_unique_minority_p6 hand'
      let m' := xor (neg j') maj'
      have hforce_z : ∃ cz' : Bool, ∀ x : ZMod p521_n, x ≠ 0 →
          Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j' = !m' →
          P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z) = !cz' := by
        rcases hread with hLz | hRz
        · refine ⟨cL', fun x hx hm => ?_⟩
          have htr := htrace_out x hx j'
          rw [B2Program.trace_gate, P.eval_eq_lines, hL', hR', hLz, hm] at htr
          have htr' : (P.lines (gOut j')).op
              (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z))
              (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (rightChild (gOut j')))) = !maj' := by
            rw [htr]; dsimp only [m']; cases neg j' <;> cases maj' <;> rfl
          exact ((hmin' _ _).mp htr').1
        · refine ⟨cR', fun x hx hm => ?_⟩
          have htr := htrace_out x hx j'
          rw [B2Program.trace_gate, P.eval_eq_lines, hL', hR', hRz, hm] at htr
          have htr' : (P.lines (gOut j')).op
              (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (leftChild (gOut j'))))
              (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z)) = !maj' := by
            rw [htr]; dsimp only [m']; cases neg j' <;> cases maj' <;> rfl
          exact ((hmin' _ _).mp htr').2
      obtain ⟨cz', hcz'⟩ := hforce_z
      have hcz_eq : cz' = cz := by
        by_contra hne_c
        have hnot_eq : (!cz') = cz := by cases cz' <;> cases cz <;> first | exact absurd rfl hne_c | rfl
        obtain ⟨k, hlo, hhi, hk1, hk2⟩ := p521_exact_all4_output_pair j' j hj' (!m') (!majOut)
        have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
        have h1 : Cmat.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) j' = !m' := by
          rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j', hk1]
        have hz_eq := (hcz' (k : ZMod p521_n) hne0 h1).trans hnot_eq
        have hj_forced := hctrl_j (k : ZMod p521_n) hne0 hz_eq
        rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hk2] at hj_forced
        cases majOut <;> simp at hj_forced
      subst hcz_eq
      exact ⟨m', hcz'⟩
    have hctrl_L : ∀ x : ZMod p521_n, x ≠ 0 →
        P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (leftChild (gOut j))) = cL →
        Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j = majOut := by
      intro x hx hzc
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR, hzc, andType_ctrl_left_p6 hmin] at htr
      exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm
    have hctrl_R : ∀ x : ZMod p521_n, x ≠ 0 →
        P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (rightChild (gOut j))) = cR →
        Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j = majOut := by
      intro x hx hzc
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR, hzc, andType_ctrl_right_p6 hmin] at htr
      exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm
    obtain ⟨m₁, hm₁⟩ := hsame_ctrl j₁ hj1j hu₁A (leftChild (gOut j)) cL hctrl_L hu₁_read
    obtain ⟨m₃, hm₃⟩ := hsame_ctrl j₃ hj3j hu₃A (rightChild (gOut j)) cR hctrl_R hu₃_read
    obtain ⟨k, hlo, hhi, hk1, hkj, hk3⟩ :=
      p521_exact_all8_output_triple j₁ j j₃ hj1j hj13 hj3j.symm (!m₁) majOut (!m₃)
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have hval1 : Cmat.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) j₁ = !m₁ := by
      rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₁, hk1]
    have hval3 : Cmat.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) j₃ = !m₃ := by
      rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₃, hk3]
    have hzL := hm₁ (k : ZMod p521_n) hne0 hval1
    have hzR := hm₃ (k : ZMod p521_n) hne0 hval3
    have htr := htrace_out (k : ZMod p521_n) hne0 j
    rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR, hzL, hzR,
      (hmin (!cL) (!cR)).mpr ⟨rfl, rfl⟩,
      exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at htr
    dsimp only [majOut] at htr
    cases neg j <;> cases maj <;> simp at htr
  exact star_leaf_injection_card_46 A_NN leftChild rightChild
    (fun u hu => (hAout_children_gates u (Finset.mem_filter.mp hu).1).2.2)
    hANN_no_two_deg2

private lemma b2_exact_lmix_child_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j))
    (hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2)
    (lmixChild : Fin s → Fin s)
    (hlmix_def : lmixChild = fun u =>
      match (P.lines u).left, (P.lines u).right with
      | .gate v, .input _ => v
      | .input _, .gate v => v
      | _, _ => u)
    (L_mix : Finset (Fin s))
    (hLmix_struct : ∀ u ∈ L_mix, ∃ (j : Fin 521) (v : Fin s) (a : Fin 1043) (c : Bool),
      u = gOut j ∧ 1 ≤ a.val ∧
      ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
       (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
      ∀ x : ZMod p521_n, x ≠ 0 →
        Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j =
          xor c (xor (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v))
                     (encodeP521Point (zmodSMul p521_n x p521_G) a))) :
    (∀ u ∈ L_mix, lmixChild u ∈
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
          (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true) ∪
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
          (gateDirectInputsP6 P v).card = 0)) ∧
    Set.InjOn lmixChild L_mix := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let I_1A : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true
  constructor
  · intro u hu
    obtain ⟨j, v, a, c, rfl, ha1, hlr, hev⟩ := hLmix_struct u hu
    have hlc : lmixChild (gOut j) = v := by
      rw [hlmix_def]; rcases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rw [hlc]
    have hv_I : v ∈ I := by
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hvO => ?_⟩
      rcases Finset.mem_image.mp hvO with ⟨j', _, hv_eq⟩
      have hne_jj : j ≠ j' := by
        rintro rfl
        rcases hlr with ⟨hl, _⟩ | ⟨_, hr⟩
        · have hlt := P.lines_left_lt (gOut j); rw [hl, ← hv_eq] at hlt; exact lt_irrefl _ hlt
        · have hlt := P.lines_right_lt (gOut j); rw [hr, ← hv_eq] at hlt; exact lt_irrefl _ hlt
      obtain ⟨k', hlo', hhi', hk1, hk2, hxa⟩ :=
        p521_exact_all8_pair_output_coord j j' hne_jj ⟨a.val - 1, by omega⟩
          false (!(xor c (xor (neg j') false))) false
      have ha_eq : (⟨(⟨a.val - 1, by omega⟩ : Fin 1042).val + 1, by omega⟩ : Fin 1043) = a :=
        Fin.ext (by dsimp; omega)
      rw [ha_eq] at hxa
      have hne0' := zmod_p521_ne_zero_of_unique_range_46 hlo' hhi'
      have he1 := hev (k' : ZMod p521_n) hne0'
      have he2 := htrace_out (k' : ZMod p521_n) hne0' j'
      rw [hv_eq] at he2; rw [he2, hxa,
        exact_b2_eval_at_unique_46 Cmat hCmat hlo' hhi' j,
        exact_b2_eval_at_unique_46 Cmat hCmat hlo' hhi' j', hk1, hk2] at he1
      cases c <;> cases neg j' <;> simp at he1
    have hforb := p521_exact_b2_lmix_child_forbidden Cmat hCmat P v j a ha1 c hev
    have hv_not_I2 : v ∉ I_2 := by
      intro hv2
      have hcard2 := (Finset.mem_filter.mp hv2).2
      cases hl : (P.lines v).left with
      | gate _ =>
          have : (gateDirectInputsP6 P v).card ≤ 1 := by
            unfold gateDirectInputsP6; rw [hl]; cases (P.lines v).right <;> simp
          omega
      | input b =>
          cases hr : (P.lines v).right with
          | gate _ =>
              have : (gateDirectInputsP6 P v).card ≤ 1 := by
                unfold gateDirectInputsP6; rw [hl, hr]; simp
              omega
          | input d =>
              have hbd : b ≠ d := fun h => (hnorm v).1 (by rw [hl, hr, h])
              exact hforb.1 b d ((hno0 v).1 b hl) ((hno0 v).2 d hr) hbd (hnorm v).2 hl hr
    have hv_not_I1A : v ∉ I_1A := by
      intro hv1a
      rcases (Finset.mem_filter.mp hv1a).2 with ⟨hcard1, hand⟩
      cases hl : (P.lines v).left with
      | input b => exact hforb.2 hand b ((hno0 v).1 b hl) (Or.inl hl)
      | gate _ =>
          cases hr : (P.lines v).right with
          | input b => exact hforb.2 hand b ((hno0 v).2 b hr) (Or.inr hr)
          | gate _ =>
              have : (gateDirectInputsP6 P v).card = 0 := by
                unfold gateDirectInputsP6; rw [hl, hr]; simp
              omega
    have hle := hdirect_le2 v
    by_cases hc0 : (gateDirectInputsP6 P v).card = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv_I, hc0⟩)
    · have hc1 : (gateDirectInputsP6 P v).card = 1 := by
        by_contra hne1; exact hv_not_I2 (Finset.mem_filter.mpr ⟨hv_I, by omega⟩)
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm v).2 with hlin | hand
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv_I, hc1, hlin⟩)
      · exact absurd (Finset.mem_filter.mpr ⟨hv_I, hc1, hand⟩) hv_not_I1A
  · intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne_u
    obtain ⟨j₁, v₁, a₁, c₁, rfl, ha₁, hlr₁, hev₁⟩ := hLmix_struct u₁ hu₁
    obtain ⟨j₂, v₂, a₂, c₂, rfl, ha₂, hlr₂, hev₂⟩ := hLmix_struct u₂ hu₂
    have hv_eq : v₁ = v₂ := by
      have h1 : lmixChild (gOut j₁) = v₁ := by rw [hlmix_def]; rcases hlr₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      have h2 : lmixChild (gOut j₂) = v₂ := by rw [hlmix_def]; rcases hlr₂ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      rw [← h1, ← h2]; exact heq
    subst hv_eq
    have hjne : j₁ ≠ j₂ := fun h => hne_u (congrArg gOut h)
    obtain ⟨k, hlo, hhi, hneq⟩ :=
      p521_exact_no_pair_xor_coord2_nonzero j₁ j₂ hjne a₁ a₂ ha₁ ha₂ (xor c₁ c₂)
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have h1 := hev₁ (k : ZMod p521_n) hne0
    have h2 := hev₂ (k : ZMod p521_n) hne0
    rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₁] at h1
    rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₂] at h2
    apply hneq
    rw [h1, h2]
    generalize P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate v₁) = tv
    generalize encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G) a₁ = xa1
    generalize encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G) a₂ = xa2
    cases c₁ <;> cases c₂ <;> cases tv <;> cases xa1 <;> cases xa2 <;> rfl

private lemma b2_exact_aout_child_spec_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j))
    (hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2)
    (leftChild rightChild lmixChild : Fin s → Fin s)
    (hlmix_def : lmixChild = fun u =>
      match (P.lines u).left, (P.lines u).right with
      | .gate v, .input _ => v
      | .input _, .gate v => v
      | _, _ => u)
    (hLmix_struct : ∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0),
      ∃ (j : Fin 521) (v : Fin s) (a : Fin 1043) (c : Bool),
        u = gOut j ∧ 1 ≤ a.val ∧
        ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
         (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
        ∀ x : ZMod p521_n, x ≠ 0 →
          Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j =
            xor c (xor (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v))
                       (encodeP521Point (zmodSMul p521_n x p521_G) a)))
    (hAout_children_gates : ∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isAndTypeB2Op (P.lines u).op = true),
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u) :
    ∀ u ∈ ((Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true),
      ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) →
      z ∈ ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
          (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true) ∨
      z ∈ ((((Finset.univ \ Finset.univ.image gOut).filter fun v =>
              (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true) ∪
            ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
              (gateDirectInputsP6 P v).card = 0)) \
           (((Finset.univ.image gOut).filter fun u =>
              isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0).image lmixChild)) := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let L_mix : Finset (Fin s) := O.filter fun u =>
    isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let F_L : Finset (Fin s) := L_mix.image lmixChild
  intro u hu z hz
  rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩
  rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨hL_eq, hR_eq, _⟩ := hAout_children_gates (gOut j) hu
  obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
  let majOut := xor (neg j) maj
  have hctrl_z : ∃ cz : Bool, ∀ x : ZMod p521_n, x ≠ 0 →
      (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z) = cz →
        Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j = majOut) ∧
      (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j = !majOut →
        P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z) = !cz) := by
    rcases hz with hLz | hRz
    · refine ⟨cL, fun x hx => ?_⟩
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL_eq, hR_eq, hLz] at htr
      constructor
      · intro hzc
        rw [hzc, andType_ctrl_left_p6 hmin] at htr
        exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm
      · intro hne_m
        have htr' : (P.lines (gOut j)).op
            (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z))
            (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (rightChild (gOut j)))) = !maj := by
          rw [htr, hne_m]; dsimp only [majOut]; cases neg j <;> cases maj <;> rfl
        exact ((hmin _ _).mp htr').1
    · refine ⟨cR, fun x hx => ?_⟩
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL_eq, hR_eq, hRz] at htr
      constructor
      · intro hzc
        rw [hzc, andType_ctrl_right_p6 hmin] at htr
        exact (bool_xor_eq_iff (neg j) _ maj).mp htr.symm
      · intro hne_m
        have htr' : (P.lines (gOut j)).op
            (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (leftChild (gOut j))))
            (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate z)) = !maj := by
          rw [htr, hne_m]; dsimp only [majOut]; cases neg j <;> cases maj <;> rfl
        exact ((hmin _ _).mp htr').2
  obtain ⟨cz, hcz⟩ := hctrl_z
  have hz_I : z ∈ I := by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hzO => ?_⟩
    rcases Finset.mem_image.mp hzO with ⟨j', _, hz_eq⟩
    have hne_jj : j' ≠ j := by
      intro hEq; subst hEq
      rcases hz with hLz | hRz
      · have hlt := P.lines_left_lt (gOut j'); rw [hL_eq, hLz, ← hz_eq] at hlt; exact lt_irrefl _ hlt
      · have hlt := P.lines_right_lt (gOut j'); rw [hR_eq, hRz, ← hz_eq] at hlt; exact lt_irrefl _ hlt
    obtain ⟨k, hlo, hhi, hk1, hk2⟩ :=
      p521_exact_all4_output_pair j' j hne_jj (xor (neg j') cz) (!majOut)
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have htr' := htrace_out (k : ZMod p521_n) hne0 j'
    rw [hz_eq, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j', hk1] at htr'
    have hzc : P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate z) = cz := by
      rw [htr']; cases neg j' <;> cases cz <;> rfl
    have hforced := (hcz (k : ZMod p521_n) hne0).1 hzc
    rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hk2] at hforced
    cases majOut <;> simp at hforced
  have hz_not_I2 : z ∉ I_2 := by
    intro hz2
    have hcard2 := (Finset.mem_filter.mp hz2).2
    cases hl : (P.lines z).left with
    | gate _ =>
        have : (gateDirectInputsP6 P z).card ≤ 1 := by
          unfold gateDirectInputsP6; rw [hl]; cases (P.lines z).right <;> simp
        omega
    | input a =>
        cases hr : (P.lines z).right with
        | gate _ =>
            have : (gateDirectInputsP6 P z).card ≤ 1 := by
              unfold gateDirectInputsP6; rw [hl, hr]; simp
            omega
        | input b =>
            have ha1 := (hno0 z).1 a hl
            have hb1 := (hno0 z).2 b hr
            have hab : a ≠ b := fun h => (hnorm z).1 (by rw [hl, hr, h])
            let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
            let b' : Fin 1042 := ⟨b.val - 1, by omega⟩
            have hab' : a' ≠ b' := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
            have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
            have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 1043) = b := Fin.ext (by dsimp [b']; omega)
            obtain ⟨ba, bb, hop⟩ := essential_surjective_46 (hnorm z).2 cz
            obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ :=
              p521_exact_all_octants j a' b' hab' (!majOut) ba bb
            rw [ha_eq] at hxa; rw [hb_eq] at hxb
            have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
            have hzc : P.trace (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) (.gate z) = cz := by
              rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr,
                B2Program.trace_input, B2Program.trace_input, hxa, hxb, hop]
            have hforced := (hcz (k : ZMod p521_n) hne0).1 hzc
            rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at hforced
            cases majOut <;> simp at hforced
  have hz_not_FL : z ∉ F_L := by
    intro hzFL
    rcases Finset.mem_image.mp hzFL with ⟨u₂, hu₂, hlc⟩
    obtain ⟨j₂, v₂, a, c₂, rfl, ha1, hlr₂, hev₂⟩ := hLmix_struct u₂ hu₂
    have hv₂_eq : v₂ = z := by
      have h1 : lmixChild (gOut j₂) = v₂ := by rw [hlmix_def]; rcases hlr₂ with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]
      rw [← h1, hlc]
    subst hv₂_eq
    have hjne : j ≠ j₂ := by
      rintro rfl
      have hlin2 := (Finset.mem_filter.mp hu₂).2.1
      unfold isAndTypeB2Op at hand; simp [hlin2] at hand
    let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
    obtain ⟨k, hlo, hhi, hk1, hk2, hxa⟩ :=
      p521_exact_all8_pair_output_coord j j₂ hjne a' (!majOut) (!(xor c₂ (xor (!cz) false))) false
    rw [ha_eq] at hxa
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have hval1 : Cmat.eval (encodeP521Point (zmodSMul p521_n (k : ZMod p521_n) p521_G)) j = !majOut := by
      rw [exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hk1]
    have hz_forced := (hcz (k : ZMod p521_n) hne0).2 hval1
    have hval2 := hev₂ (k : ZMod p521_n) hne0
    rw [hz_forced, hxa, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j₂, hk2] at hval2
    cases c₂ <;> cases cz <;> simp at hval2
  have hle := hdirect_le2 z
  by_cases hc0 : (gateDirectInputsP6 P z).card = 0
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz_I, hc0⟩), hz_not_FL⟩)
  · have hc1 : (gateDirectInputsP6 P z).card = 1 := by
      by_contra hne1; exact hz_not_I2 (Finset.mem_filter.mpr ⟨hz_I, by omega⟩)
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm z).2 with hlin | hand'
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz_I, hc1, hlin⟩), hz_not_FL⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz_I, hc1, hand'⟩)

private lemma b2_exact_output_direct_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j)) :
    (∀ j : Fin 521, isAndTypeB2Op (P.lines (gOut j)).op = true →
      ∀ a : Fin 1043, (P.lines (gOut j)).left ≠ .input a ∧ (P.lines (gOut j)).right ≠ .input a) ∧
    (∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0),
      ∃ (j : Fin 521) (v : Fin s) (a : Fin 1043) (c : Bool),
        u = gOut j ∧ 1 ≤ a.val ∧
        ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
         (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
        ∀ x : ZMod p521_n, x ≠ 0 →
          Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j =
            xor c (xor (P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v))
                       (encodeP521Point (zmodSMul p521_n x p521_G) a))) := by
  have hAnd_no_in : ∀ j : Fin 521, isAndTypeB2Op (P.lines (gOut j)).op = true →
      ∀ a : Fin 1043, (P.lines (gOut j)).left ≠ .input a ∧ (P.lines (gOut j)).right ≠ .input a := by
    intro j hand a
    obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    let majOut := xor (neg j) maj
    constructor
    · intro hl
      have ha1 : 1 ≤ a.val := (hno0 (gOut j)).1 a hl
      let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
      let d' : Fin 1042 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have had : a' ≠ d' := by
        intro h; have hv := congrArg Fin.val h; by_cases h0 : a'.val = 0 <;> simp [d', h0] at hv
      have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
      obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ := p521_exact_all_octants j a' d' had (!majOut) cL false
      rw [ha_eq] at hxa
      have htr := htrace_out (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi) j
      rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, hxa,
        andType_ctrl_left_p6 hmin, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at htr
      dsimp only [majOut] at htr; cases neg j <;> cases maj <;> simp at htr
    · intro hr
      have ha1 : 1 ≤ a.val := (hno0 (gOut j)).2 a hr
      let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
      let d' : Fin 1042 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have had : a' ≠ d' := by
        intro h; have hv := congrArg Fin.val h; by_cases h0 : a'.val = 0 <;> simp [d', h0] at hv
      have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
      obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ := p521_exact_all_octants j a' d' had (!majOut) cR false
      rw [ha_eq] at hxa
      have htr := htrace_out (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi) j
      rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, hxa,
        andType_ctrl_right_p6 hmin, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at htr
      dsimp only [majOut] at htr; cases neg j <;> cases maj <;> simp at htr
  have hLin_not_both_in : ∀ j : Fin 521, isLinearB2Op (P.lines (gOut j)).op = true →
      ∀ a b : Fin 1043, (P.lines (gOut j)).left = .input a →
        (P.lines (gOut j)).right = .input b → False := by
    intro j hlin a b hl hr
    have ha1 : 1 ≤ a.val := (hno0 (gOut j)).1 a hl
    have hb1 : 1 ≤ b.val := (hno0 (gOut j)).2 b hr
    have hab : a ≠ b := fun h => (hnorm (gOut j)).1 (by rw [hl, hr, h])
    let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
    let b' : Fin 1042 := ⟨b.val - 1, by omega⟩
    have hab' : a' ≠ b' := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
    have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 1043) = b := Fin.ext (by dsimp [b']; omega)
    let target := xor (neg j) ((P.lines (gOut j)).op false false)
    obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ := p521_exact_all_octants j a' b' hab' (!target) false false
    rw [ha_eq] at hxa; rw [hb_eq] at hxb
    have htr := htrace_out (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi) j
    rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, B2Program.trace_input,
      hxa, hxb, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at htr
    dsimp only [target] at htr
    cases neg j <;> cases (P.lines (gOut j)).op false false <;> simp at htr
  refine ⟨hAnd_no_in, fun u hu => ?_⟩
  rcases Finset.mem_filter.mp hu with ⟨huO, hlin, hne0⟩
  rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨c0, hc0⟩ := linear_eq_xor_const hlin
  cases hl : (P.lines (gOut j)).left with
  | gate v =>
      cases hr : (P.lines (gOut j)).right with
      | gate _ => exfalso; apply hne0; simp [gateDirectInputsP6, hl, hr]
      | input a =>
          have ha1 : 1 ≤ a.val := (hno0 (gOut j)).2 a hr
          refine ⟨j, v, a, xor (neg j) c0, rfl, ha1, Or.inl ⟨rfl, rfl⟩, fun x hx => ?_⟩
          have htr := htrace_out x hx j
          rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
          have h2 := (bool_xor_eq_iff (neg j) _ _).mp htr.symm
          rw [h2]
          cases neg j <;> cases c0 <;>
            cases P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v) <;>
            cases encodeP521Point (zmodSMul p521_n x p521_G) a <;> rfl
  | input a =>
      cases hr : (P.lines (gOut j)).right with
      | input b => exact absurd hr (hLin_not_both_in j hlin a b hl)
      | gate v =>
          have ha1 : 1 ≤ a.val := (hno0 (gOut j)).1 a hl
          refine ⟨j, v, a, xor (neg j) c0, rfl, ha1, Or.inr ⟨rfl, rfl⟩, fun x hx => ?_⟩
          have htr := htrace_out x hx j
          rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
          have h2 := (bool_xor_eq_iff (neg j) _ _).mp htr.symm
          rw [h2]
          cases neg j <;> cases c0 <;>
            cases P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v) <;>
            cases encodeP521Point (zmodSMul p521_n x p521_G) a <;> rfl

private lemma b2_exact_c5_zmn_pnn_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j))
    (leftChild rightChild : Fin s → Fin s)
    (A_out I_1A I_non1A_fA : Finset (Fin s))
    (hA_eq : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u)
    (hAout_child_spec : ∀ u ∈ A_out, ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) →
      z ∈ I_1A ∨ z ∈ I_non1A_fA)
    (hI1A_partner_isolated : ∀ u₁ ∈ A_out, ∀ (v z : Fin s),
      ((leftChild u₁ = v ∧ rightChild u₁ = z) ∨ (leftChild u₁ = z ∧ rightChild u₁ = v)) →
      v ∈ I_1A →
      ∀ u₂ ∈ A_out, u₂ ≠ u₁ → leftChild u₂ ≠ z ∧ rightChild u₂ ≠ z) :
    (A_out.filter fun u =>
      (leftChild u ∈ I_1A ∧ rightChild u ∉ I_1A) ∨ (leftChild u ∉ I_1A ∧ rightChild u ∈ I_1A)).card +
    (A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A).card +
    (if (A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A).Nonempty then 1 else 0) ≤
    I_non1A_fA.card := by
  let A_MN : Finset (Fin s) := A_out.filter fun u =>
    (leftChild u ∈ I_1A ∧ rightChild u ∉ I_1A) ∨ (leftChild u ∉ I_1A ∧ rightChild u ∈ I_1A)
  let A_NN : Finset (Fin s) := A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A
  let zMN : Fin s → Fin s := fun u =>
    if leftChild u ∈ I_1A then rightChild u else leftChild u
  let Z_MN : Finset (Fin s) := A_MN.image zMN
  let P_NN : Finset (Fin s) := A_NN.biUnion fun u => {leftChild u, rightChild u}
  have hZMN_isolated : ∀ u ∈ A_MN, zMN u ∈ I_non1A_fA ∧
      ∀ u₂ ∈ A_out, u₂ ≠ u → leftChild u₂ ≠ zMN u ∧ rightChild u₂ ≠ zMN u := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, hLR⟩
    rcases hLR with ⟨hL1A, hRnot⟩ | ⟨hLnot, hR1A⟩
    · have hz : zMN u = rightChild u := by simp [zMN, hL1A]
      rw [hz]
      refine ⟨?_, hI1A_partner_isolated u huA (leftChild u) (rightChild u) (Or.inl ⟨rfl, rfl⟩) hL1A⟩
      rcases hAout_child_spec u huA (rightChild u) (Or.inr rfl) with h1A | hnon
      · exact absurd h1A hRnot
      · exact hnon
    · have hz : zMN u = leftChild u := by simp [zMN, hLnot]
      rw [hz]
      refine ⟨?_, hI1A_partner_isolated u huA (rightChild u) (leftChild u) (Or.inr ⟨rfl, rfl⟩) hR1A⟩
      rcases hAout_child_spec u huA (leftChild u) (Or.inl rfl) with h1A | hnon
      · exact absurd h1A hLnot
      · exact hnon
  have hZMN_card : Z_MN.card = A_MN.card := by
    refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq => ?_
    by_contra hne
    have hiso := (hZMN_isolated u₁ hu₁).2 u₂ (Finset.mem_filter.mp hu₂).1 (Ne.symm hne)
    rcases (Finset.mem_filter.mp hu₂).2 with ⟨hL2, _⟩ | ⟨hL2, _⟩
    · have hz2 : zMN u₂ = rightChild u₂ := by simp [zMN, hL2]
      exact hiso.2 (hz2.symm.trans heq.symm)
    · have hz2 : zMN u₂ = leftChild u₂ := by simp [zMN, hL2]
      exact hiso.1 (hz2.symm.trans heq.symm)
  have hZMN_sub : Z_MN ⊆ I_non1A_fA := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩; exact (hZMN_isolated u hu).1
  have hPNN_sub : P_NN ⊆ I_non1A_fA := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hzu⟩
    rcases Finset.mem_filter.mp hu with ⟨huA, hLnot, hRnot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
    rcases hzu with rfl | rfl
    · rcases hAout_child_spec u huA (leftChild u) (Or.inl rfl) with h | h
      · exact absurd h hLnot
      · exact h
    · rcases hAout_child_spec u huA (rightChild u) (Or.inr rfl) with h | h
      · exact absurd h hRnot
      · exact h
  have hZMN_PNN_disj : Disjoint Z_MN P_NN := by
    rw [Finset.disjoint_left]
    intro z hzMN hzNN
    rcases Finset.mem_image.mp hzMN with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_biUnion.mp hzNN with ⟨u₂, hu₂, hzu₂⟩
    have hne : u₂ ≠ u₁ := by
      rintro rfl
      rcases (Finset.mem_filter.mp hu₁).2 with ⟨hL, _⟩ | ⟨_, hR⟩
      · exact (Finset.mem_filter.mp hu₂).2.1 hL
      · exact (Finset.mem_filter.mp hu₂).2.2 hR
    have hiso := (hZMN_isolated u₁ hu₁).2 u₂ (Finset.mem_filter.mp hu₂).1 hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu₂
    rcases hzu₂ with h | h
    · exact hiso.1 h.symm
    · exact hiso.2 h.symm
  have hANN_star : A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ P_NN.card :=
    b2_exact_ann_star_46 Cmat hCmat P neg gOut htrace_out
      leftChild rightChild A_out I_1A hA_eq hAout_children_gates
  have hcard := Finset.card_le_card (Finset.union_subset hZMN_sub hPNN_sub)
  rw [Finset.card_union_of_disjoint hZMN_PNN_disj, hZMN_card] at hcard
  change A_MN.card + A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ I_non1A_fA.card
  omega

private lemma b2_exact_c1_i2_bottleneck_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j))
    (leftChild rightChild : Fin s → Fin s)
    (hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2)
    (hAnd_zero : ∀ u ∈ ((Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true),
      (gateDirectInputsP6 P u).card = 0)
    (hLmix_card1 : ∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0),
      (gateDirectInputsP6 P u).card ≤ 1)
    (A_MM : Finset (Fin s))
    (hAMM_same_coord : ∀ u ∈ A_MM, gateDirectInputsP6 P (rightChild u) = gateDirectInputsP6 P (leftChild u))
    (hLMM_RMM_disj : Disjoint (A_MM.image leftChild) (A_MM.image rightChild))
    (hLMM_sub : A_MM.image leftChild ⊆ ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true))
    (hRMM_sub : A_MM.image rightChild ⊆ ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true))
    (hRMM_card : (A_MM.image rightChild).card = A_MM.card) :
    521 + A_MM.card ≤
      ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0).card +
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 2).card +
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true).card +
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true).card := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let L_mix : Finset (Fin s) := O.filter fun u =>
    isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let I_1A : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true
  let I_1L : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true
  let R_MM : Finset (Fin s) := A_MM.image rightChild
  let S_gates : Finset (Fin s) := L_mix ∪ (I_1A \ R_MM) ∪ I_1L
  let S_direct : Finset (Fin 1043) := S_gates.biUnion (gateDirectInputsP6 P)
  have hnonI2_sub : ∀ u : Fin s, u ∉ I_2 → gateDirectInputsP6 P u ⊆ S_direct := by
    intro u hu2 a ha
    have hpos : (gateDirectInputsP6 P u).card ≠ 0 := Finset.card_ne_zero.mpr ⟨a, ha⟩
    by_cases huO : u ∈ O
    · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm u).2 with hlin | hand
      · exact Finset.mem_biUnion.mpr ⟨u,
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huO, hlin, hpos⟩)), ha⟩
      · exact absurd (hAnd_zero u (Finset.mem_filter.mpr ⟨huO, hand⟩)) hpos
    · have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huO⟩
      have hle := hdirect_le2 u
      have hc1 : (gateDirectInputsP6 P u).card = 1 := by
        by_contra hne1; exact hu2 (Finset.mem_filter.mpr ⟨huI, by omega⟩)
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm u).2 with hlin | hand
      · exact Finset.mem_biUnion.mpr ⟨u,
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, hc1, hlin⟩), ha⟩
      · have huI1A : u ∈ I_1A := Finset.mem_filter.mpr ⟨huI, hc1, hand⟩
        by_cases huR : u ∈ R_MM
        · rcases Finset.mem_image.mp huR with ⟨u₀, hu₀, rfl⟩
          rw [hAMM_same_coord u₀ hu₀] at ha
          have hL_in : leftChild u₀ ∈ I_1A := hLMM_sub (Finset.mem_image_of_mem leftChild hu₀)
          have hL_notR : leftChild u₀ ∉ R_MM :=
            Finset.disjoint_left.mp hLMM_RMM_disj (Finset.mem_image_of_mem leftChild hu₀)
          exact Finset.mem_biUnion.mpr ⟨leftChild u₀,
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL_in, hL_notR⟩)), ha⟩
        · exact Finset.mem_biUnion.mpr ⟨u,
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huI1A, huR⟩)), ha⟩
  let nz : Finset (ZMod p521_n) := Finset.univ.erase 0
  let f : {x : ZMod p521_n // x ∈ nz} → (I_2 → Bool) × (S_direct → Bool) :=
    fun x =>
      (fun v => P.trace (encodeP521Point (zmodSMul p521_n x.1 p521_G)) (.gate v.1),
       fun a => encodeP521Point (zmodSMul p521_n x.1 p521_G) a.1)
  have hfinj : Function.Injective f := by
    intro x₁ x₂ hfeq
    apply Subtype.ext
    have hx₁ : x₁.1 ≠ 0 := Finset.ne_of_mem_erase x₁.2
    have hx₂ : x₂.1 ≠ 0 := Finset.ne_of_mem_erase x₂.2
    set xb₁ := encodeP521Point (zmodSMul p521_n x₁.1 p521_G)
    set xb₂ := encodeP521Point (zmodSMul p521_n x₂.1 p521_G)
    have hfst : ∀ v : I_2, P.trace xb₁ (.gate v.1) = P.trace xb₂ (.gate v.1) :=
      fun v => congrFun (congrArg Prod.fst hfeq) v
    have hsnd : ∀ a : S_direct, xb₁ a.1 = xb₂ a.1 :=
      fun a => congrFun (congrArg Prod.snd hfeq) a
    have hall : ∀ (idx : ℕ) (hidx : idx < s),
        P.trace xb₁ (.gate ⟨idx, hidx⟩) = P.trace xb₂ (.gate ⟨idx, hidx⟩) := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
          intro hidx
          let u : Fin s := ⟨idx, hidx⟩
          by_cases hu2 : u ∈ I_2
          · exact hfst ⟨u, hu2⟩
          · rw [B2Program.trace_gate, B2Program.trace_gate, P.eval_eq_lines, P.eval_eq_lines]
            have hL : P.trace xb₁ (P.lines u).left = P.trace xb₂ (P.lines u).left := by
              have hlt := P.lines_left_lt u
              cases hl : (P.lines u).left with
              | gate v => rw [hl] at hlt; exact ih v.val hlt v.isLt
              | input a =>
                  have ha : a ∈ gateDirectInputsP6 P u := by unfold gateDirectInputsP6; rw [hl]; simp
                  exact hsnd ⟨a, hnonI2_sub u hu2 ha⟩
            have hR : P.trace xb₁ (P.lines u).right = P.trace xb₂ (P.lines u).right := by
              have hlt := P.lines_right_lt u
              cases hr : (P.lines u).right with
              | gate v => rw [hr] at hlt; exact ih v.val hlt v.isLt
              | input a =>
                  have ha : a ∈ gateDirectInputsP6 P u := by unfold gateDirectInputsP6; rw [hr]; simp
                  exact hsnd ⟨a, hnonI2_sub u hu2 ha⟩
            rw [hL, hR]
    have heval_eq : Cmat.eval xb₁ = Cmat.eval xb₂ := by
      funext j
      have htr := hall (gOut j).val (gOut j).isLt
      rw [htrace_out x₁.1 hx₁ j, htrace_out x₂.1 hx₂ j] at htr
      exact bool_xor_inj htr
    have h1 := hCmat x₁.1; have h2 := hCmat x₂.1
    unfold solvesP521AtB2 at h1 h2
    rw [heval_eq] at h1
    exact h1.symm.trans h2
  have hcard_le := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_bool, ← Nat.pow_add] at hcard_le
  have hbits_ge521 : 521 ≤ I_2.card + S_direct.card := by
    by_contra hlt
    have hle520 : I_2.card + S_direct.card ≤ 520 := by omega
    have hpow : 2 ^ (I_2.card + S_direct.card) ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) hle520
    have hn_gt : 2 ^ 520 < p521_n - 1 := by decide
    omega
  have hd1 : Disjoint L_mix (I_1A \ R_MM) := Finset.disjoint_left.mpr fun u h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).2 (Finset.mem_filter.mp h1).1
  have hd2 : Disjoint (L_mix ∪ (I_1A \ R_MM)) I_1L := Finset.disjoint_left.mpr fun u h1 h2 => by
    have hlin := (Finset.mem_filter.mp h2).2.2
    have huI := (Finset.mem_filter.mp h2).1
    rcases Finset.mem_union.mp h1 with hL | h1A
    · exact (Finset.mem_sdiff.mp huI).2 (Finset.mem_filter.mp hL).1
    · have hand := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1A).1).2.2
      unfold isAndTypeB2Op at hand; simp [hlin] at hand
  have hSdirect_le : S_direct.card ≤ L_mix.card + (I_1A.card - A_MM.card) + I_1L.card := by
    have hb : S_direct.card ≤ ∑ u ∈ S_gates, (gateDirectInputsP6 P u).card := Finset.card_biUnion_le
    simp only [S_gates] at hb
    rw [Finset.sum_union hd2, Finset.sum_union hd1] at hb
    have hs_Lmix : ∑ u ∈ L_mix, (gateDirectInputsP6 P u).card ≤ L_mix.card := by
      calc _ ≤ ∑ _u ∈ L_mix, 1 := Finset.sum_le_sum hLmix_card1
        _ = L_mix.card := by simp
    have hs_I1A : ∑ u ∈ I_1A \ R_MM, (gateDirectInputsP6 P u).card = I_1A.card - A_MM.card := by
      calc _ = ∑ _u ∈ I_1A \ R_MM, 1 := Finset.sum_congr rfl fun u hu =>
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2.1
        _ = (I_1A \ R_MM).card := by simp
        _ = I_1A.card - A_MM.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRMM_sub, hRMM_card]
    have hs_I1L : ∑ u ∈ I_1L, (gateDirectInputsP6 P u).card = I_1L.card := by
      calc _ = ∑ _u ∈ I_1L, 1 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2.1
        _ = I_1L.card := by simp
    omega
  have hAMM_le_I1A : A_MM.card ≤ I_1A.card := by
    rw [← hRMM_card]; exact Finset.card_le_card hRMM_sub
  change 521 + A_MM.card ≤ L_mix.card + I_2.card + I_1A.card + I_1L.card
  omega

private lemma b2_exact_simplified_core_46 {s : ℕ}
    (Cmat : B2Circuit 1043 521) (hCmat : SolvesP521ExactB2 Cmat)
    (P : B2Program 1043 s) (e : ℕ)
    (neg : Fin 521 → Bool) (gOut : Fin 521 → Fin s)
    (hnl : 519 ≤ P.nonlinearGateCount + e)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j)) :
    520 ≤ (Finset.univ \ (Finset.univ.image gOut)).card + e := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let A_out : Finset (Fin s) := O.filter fun u => isAndTypeB2Op (P.lines u).op = true
  let L_mix : Finset (Fin s) := O.filter fun u =>
    isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let I_1A : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true
  let I_1L : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true
  let I_0 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 0
  let I_non1A : Finset (Fin s) := I_1L ∪ I_0
  have hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2 := by
    intro u; unfold gateDirectInputsP6
    cases (P.lines u).left with
    | gate _ => cases (P.lines u).right <;> simp
    | input a =>
        cases (P.lines u).right with
        | gate _ => simp
        | input b => by_cases hab : a = b <;> simp [hab]
  have hI_part : I.card = I_2.card + I_1A.card + I_1L.card + I_0.card := by
    have h12 : Disjoint I_2 I_1A := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have h123 : Disjoint (I_2 ∪ I_1A) I_1L := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_union, Finset.mem_filter, I_2, I_1A, I_1L] at hv1 hv2
      rcases hv1 with ⟨_, h2⟩ | ⟨_, _, hand⟩
      · omega
      · unfold isAndTypeB2Op at hand; simp [hv2.2.2] at hand
    have h1234 : Disjoint (I_2 ∪ I_1A ∪ I_1L) I_0 := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_union, Finset.mem_filter, I_2, I_1A, I_1L, I_0] at hv1 hv2
      rcases hv1 with (⟨_, h⟩ | ⟨_, h, _⟩) | ⟨_, h, _⟩ <;> omega
    have hunion : I = I_2 ∪ I_1A ∪ I_1L ∪ I_0 := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, I_2, I_1A, I_1L, I_0]
      constructor
      · intro hv
        have hle := hdirect_le2 v
        have h012 : (gateDirectInputsP6 P v).card = 0 ∨
            (gateDirectInputsP6 P v).card = 1 ∨
            (gateDirectInputsP6 P v).card = 2 := by omega
        rcases h012 with h0 | h1 | h2
        · exact Or.inr ⟨hv, h0⟩
        · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm v).2 with hl | ha
          · exact Or.inl (Or.inr ⟨hv, h1, hl⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hv, h1, ha⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨hv, h2⟩))
      · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    rw [hunion, Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h123,
      Finset.card_union_of_disjoint h12]
  have hI_non1A_card : I_non1A.card = I_1L.card + I_0.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
  obtain ⟨hAnd_no_in, hLmix_struct⟩ :=
    b2_exact_output_direct_46 Cmat hCmat P neg gOut hnorm hno0 htrace_out
  have hAnd_zero : ∀ u ∈ A_out, (gateDirectInputsP6 P u).card = 0 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    rw [Finset.card_eq_zero]; ext a
    simp only [gateDirectInputsP6, Finset.mem_union, Finset.notMem_empty, iff_false, not_or]
    constructor
    · cases hl : (P.lines (gOut j)).left with
      | gate _ => simp
      | input k => simp only [Finset.mem_singleton]; rintro rfl; exact (hAnd_no_in j hand a).1 hl
    · cases hr : (P.lines (gOut j)).right with
      | gate _ => simp
      | input k => simp only [Finset.mem_singleton]; rintro rfl; exact (hAnd_no_in j hand a).2 hr
  let lmixChild : Fin s → Fin s := fun u =>
    match (P.lines u).left, (P.lines u).right with
    | .gate v, .input _ => v
    | .input _, .gate v => v
    | _, _ => u
  obtain ⟨hLmix_child_mem, hLmix_inj⟩ :=
    b2_exact_lmix_child_46 Cmat hCmat P neg gOut hnorm hno0 htrace_out hdirect_le2
      lmixChild rfl L_mix hLmix_struct
  let F_L : Finset (Fin s) := L_mix.image lmixChild
  have hFL_card : F_L.card = L_mix.card := Finset.card_image_of_injOn hLmix_inj
  have hFL_sub : F_L ⊆ I_non1A := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hLmix_child_mem u hu
  let I_non1A_fA : Finset (Fin s) := I_non1A \ F_L
  have hC0 : I_non1A_fA.card + F_L.card = I_1L.card + I_0.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFL_sub, hI_non1A_card]
    have hle : F_L.card ≤ I_1L.card + I_0.card := by
      rw [← hI_non1A_card]; exact Finset.card_le_card hFL_sub
    omega
  let leftChild : Fin s → Fin s := fun u =>
    match (P.lines u).left with | .gate v => v | .input _ => u
  let rightChild : Fin s → Fin s := fun u =>
    match (P.lines u).right with | .gate v => v | .input _ => u
  have hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    cases hl : (P.lines (gOut j)).left with
    | input a => exact absurd hl (hAnd_no_in j hand a).1
    | gate vL =>
        cases hr : (P.lines (gOut j)).right with
        | input b => exact absurd hr (hAnd_no_in j hand b).2
        | gate vR =>
            have hL : leftChild (gOut j) = vL := by simp [leftChild, hl]
            have hR : rightChild (gOut j) = vR := by simp [rightChild, hr]
            refine ⟨by rw [hL], by rw [hR], fun h => (hnorm (gOut j)).1 ?_⟩
            rw [hl, hr, ← hL, ← hR, h]
  have hAout_child_spec : ∀ u ∈ A_out, ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) →
      z ∈ I_1A ∨ z ∈ I_non1A_fA :=
    b2_exact_aout_child_spec_46 Cmat hCmat P neg gOut hnorm hno0 htrace_out hdirect_le2
      leftChild rightChild lmixChild rfl hLmix_struct hAout_children_gates
  have hI1A_input_ctrl : ∀ v ∈ I_1A, ∃ (a : Fin 1043) (ca cv : Bool),
      1 ≤ a.val ∧
      gateDirectInputsP6 P v = {a} ∧
      ∀ x : ZMod p521_n,
        encodeP521Point (zmodSMul p521_n x p521_G) a = ca →
        P.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate v) = cv := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hcard1, hand⟩
    obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    cases hl : (P.lines v).left with
    | input a =>
        cases hr : (P.lines v).right with
        | input b =>
            exfalso
            have hab : a ≠ b := fun h => (hnorm v).1 (by rw [hl, hr, h])
            have hc2 : (gateDirectInputsP6 P v).card = 2 := by
              unfold gateDirectInputsP6; rw [hl, hr]; exact Finset.card_pair hab
            omega
        | gate _ =>
            refine ⟨a, cL, maj, (hno0 v).1 a hl, ?_, fun x hxa => ?_⟩
            · unfold gateDirectInputsP6; rw [hl, hr]; simp
            · rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, hxa]
              exact andType_ctrl_left_p6 hmin _
    | gate _ =>
        cases hr : (P.lines v).right with
        | gate _ =>
            exfalso
            have : (gateDirectInputsP6 P v).card = 0 := by unfold gateDirectInputsP6; rw [hl, hr]; simp
            omega
        | input a =>
            refine ⟨a, cR, maj, (hno0 v).2 a hr, ?_, fun x hxa => ?_⟩
            · unfold gateDirectInputsP6; rw [hl, hr]; simp
            · rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, hxa]
              exact andType_ctrl_right_p6 hmin _
  have hI1A_partner_isolated := b2_exact_i1a_partner_isolated_46 Cmat hCmat P neg gOut htrace_out
    leftChild rightChild A_out I_1A rfl hAout_children_gates hI1A_input_ctrl
  let A_MM : Finset (Fin s) := A_out.filter fun u => leftChild u ∈ I_1A ∧ rightChild u ∈ I_1A
  let A_MN : Finset (Fin s) := A_out.filter fun u =>
    (leftChild u ∈ I_1A ∧ rightChild u ∉ I_1A) ∨ (leftChild u ∉ I_1A ∧ rightChild u ∈ I_1A)
  let A_NN : Finset (Fin s) := A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A
  have hAout_part : A_out.card = A_MM.card + A_MN.card + A_NN.card := by
    have h12 : Disjoint A_MM A_MN := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
      rcases h2 with ⟨_, hRnot⟩ | ⟨hLnot, _⟩
      · exact hRnot h1.2
      · exact hLnot h1.1
    have h123 : Disjoint (A_MM ∪ A_MN) A_NN := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hN := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with hMM | hMN
      · exact hN.1 (Finset.mem_filter.mp hMM).2.1
      · rcases (Finset.mem_filter.mp hMN).2 with ⟨hL, _⟩ | ⟨_, hR⟩
        · exact hN.1 hL
        · exact hN.2 hR
    have hunion : A_out = A_MM ∪ A_MN ∪ A_NN := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, A_MM, A_MN, A_NN]
      constructor
      · intro hu
        by_cases hL : leftChild u ∈ I_1A
        · by_cases hR : rightChild u ∈ I_1A
          · exact Or.inl (Or.inl ⟨hu, hL, hR⟩)
          · exact Or.inl (Or.inr ⟨hu, Or.inl ⟨hL, hR⟩⟩)
        · by_cases hR : rightChild u ∈ I_1A
          · exact Or.inl (Or.inr ⟨hu, Or.inr ⟨hL, hR⟩⟩)
          · exact Or.inr ⟨hu, hL, hR⟩
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
    rw [hunion, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]
  have hAMM_same_coord : ∀ u ∈ A_MM,
      gateDirectInputsP6 P (rightChild u) = gateDirectInputsP6 P (leftChild u) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, hL1A, hR1A⟩
    rcases Finset.mem_filter.mp huA with ⟨huO, _⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    obtain ⟨hL_eq, hR_eq, _⟩ := hAout_children_gates (gOut j) huA
    obtain ⟨a, ca, cvL, ha1, hdirL, hctrlL⟩ := hI1A_input_ctrl (leftChild (gOut j)) hL1A
    obtain ⟨b, cb, cvR, hb1, hdirR, hctrlR⟩ := hI1A_input_ctrl (rightChild (gOut j)) hR1A
    rw [hdirL, hdirR]
    by_contra hne_set
    have hab : a ≠ b := fun h => hne_set (by rw [h])
    let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
    let b' : Fin 1042 := ⟨b.val - 1, by omega⟩
    have hab' : a' ≠ b' := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
    have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 1043) = b := Fin.ext (by dsimp [b']; omega)
    let forced : Bool := xor (neg j) ((P.lines (gOut j)).op cvL cvR)
    obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ := p521_exact_all_octants j a' b' hab' (!forced) ca cb
    rw [ha_eq] at hxa; rw [hb_eq] at hxb
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have htr := htrace_out (k : ZMod p521_n) hne0 j
    rw [B2Program.trace_gate, P.eval_eq_lines, hL_eq, hR_eq,
      hctrlL _ hxa, hctrlR _ hxb, exact_b2_eval_at_unique_46 Cmat hCmat hlo hhi j, hkj] at htr
    dsimp only [forced] at htr
    cases neg j <;> cases (P.lines (gOut j)).op cvL cvR <;> simp at htr
  let L_MM : Finset (Fin s) := A_MM.image leftChild
  let R_MM : Finset (Fin s) := A_MM.image rightChild
  have hRMM_inj : Set.InjOn rightChild A_MM := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hA1 := (Finset.mem_filter.mp hu₁).1
    have hA2 := (Finset.mem_filter.mp hu₂).1
    have hL1A := (Finset.mem_filter.mp hu₁).2.1
    exact (hI1A_partner_isolated u₁ hA1 (leftChild u₁) (rightChild u₁) (Or.inl ⟨rfl, rfl⟩) hL1A u₂ hA2 (Ne.symm hne)).2 heq.symm
  have hLMM_RMM_disj : Disjoint L_MM R_MM := by
    rw [Finset.disjoint_left]
    intro w hwL hwR
    rcases Finset.mem_image.mp hwL with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hwR with ⟨u₂, hu₂, heq⟩
    by_cases h12 : u₁ = u₂
    · subst h12
      exact (hAout_children_gates u₁ (Finset.mem_filter.mp hu₁).1).2.2 heq.symm
    · have hA1 := (Finset.mem_filter.mp hu₁).1
      have hA2 := (Finset.mem_filter.mp hu₂).1
      have hR1A := (Finset.mem_filter.mp hu₁).2.2
      exact (hI1A_partner_isolated u₁ hA1 (rightChild u₁) (leftChild u₁) (Or.inr ⟨rfl, rfl⟩) hR1A u₂ hA2 (Ne.symm h12)).2 heq
  have hLMM_sub : L_MM ⊆ I_1A := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2.1
  have hRMM_sub : R_MM ⊆ I_1A := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2.2
  have hRMM_card : R_MM.card = A_MM.card := Finset.card_image_of_injOn hRMM_inj
  have hC1' : 521 + A_MM.card ≤ L_mix.card + I_2.card + I_1A.card + I_1L.card :=
    b2_exact_c1_i2_bottleneck_46 Cmat hCmat P neg gOut hnorm htrace_out leftChild rightChild
      hdirect_le2 hAnd_zero
      (fun u hu => by
        obtain ⟨_, _, _, _, rfl, _, hlr, _⟩ := hLmix_struct u hu
        unfold gateDirectInputsP6; rcases hlr with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q])
      A_MM hAMM_same_coord hLMM_RMM_disj hLMM_sub hRMM_sub hRMM_card
  have hC2 : 519 ≤ A_MM.card + A_MN.card + A_NN.card + I_2.card + I_1A.card + I_0.card + e := by
    have hnl_sub : P.nonlinearGates ⊆ A_out ∪ (I_2 ∪ I_1A ∪ I_0) := by
      intro u hu
      have hand := (Finset.mem_filter.mp hu).2
      by_cases huO : u ∈ O
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huO, hand⟩)
      · apply Finset.mem_union_right
        have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huO⟩
        have hle := hdirect_le2 u
        have h012 : (gateDirectInputsP6 P u).card = 0 ∨
            (gateDirectInputsP6 P u).card = 1 ∨
            (gateDirectInputsP6 P u).card = 2 := by omega
        rcases h012 with h0 | h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, h0⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, h1, hand⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huI, h2⟩))
    have hle := Finset.card_le_card hnl_sub
    have hcard_u : (A_out ∪ (I_2 ∪ I_1A ∪ I_0)).card ≤ A_out.card + I_2.card + I_1A.card + I_0.card := by
      have h1 := Finset.card_union_le A_out (I_2 ∪ I_1A ∪ I_0)
      have h2 := Finset.card_union_le (I_2 ∪ I_1A) I_0
      have h3 := Finset.card_union_le I_2 I_1A
      omega
    unfold B2Program.nonlinearGateCount at hnl
    omega
  have hC5 : A_MN.card + A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ I_non1A_fA.card :=
    b2_exact_c5_zmn_pnn_46 Cmat hCmat P neg gOut htrace_out leftChild rightChild
      A_out I_1A I_non1A_fA rfl hAout_children_gates hAout_child_spec hI1A_partner_isolated
  change 520 ≤ I.card + e
  omega

private def inMapTrue0_1043_46 : Fin 1043 → B2SymWire 1043 0 :=
  fun i => if i.val = 0 then .const true else .wire false (.input i)

private lemma b2SymUnary_no_input0_1043_46 {k : ℕ} (f : Bool → Bool) (w : B2Wire 1043 k)
    (hw : ∀ a : Fin 1043, w = .input a → 1 ≤ a.val) :
    ∀ neg a, b2SymUnary f w = .wire neg (.input a) → 1 ≤ a.val := by
  unfold b2SymUnary
  cases f false <;> cases f true <;> intro neg a heq <;> simp at heq
  · exact hw a heq.2
  · exact hw a heq.2

private lemma b2SimplifyProgramOv_no_input0_aux_1043_46 :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program 1043 g),
      (∀ w neg a, (b2SimplifyProgramOv inMapTrue0_1043_46 gateOv P).env w = .wire neg (.input a) → 1 ≤ a.val) ∧
      (∀ u : Fin (b2SimplifyProgramOv inMapTrue0_1043_46 gateOv P).size,
        (∀ a, ((b2SimplifyProgramOv inMapTrue0_1043_46 gateOv P).program.lines u).left = .input a → 1 ≤ a.val) ∧
        (∀ a, ((b2SimplifyProgramOv inMapTrue0_1043_46 gateOv P).program.lines u).right = .input a → 1 ≤ a.val))
  | 0, _, .empty => by
      refine ⟨fun w neg a h => ?_, fun u => Fin.elim0 u⟩
      cases w with
      | gate u => exact Fin.elim0 u
      | input i =>
          simp only [b2SimplifyProgramOv, inMapTrue0_1043_46] at h
          by_cases hi : i.val = 0
          · simp [hi] at h
          · simp only [hi, ↓reduceIte, B2SymWire.wire.injEq, B2Wire.input.injEq] at h; omega
  | g + 1, gateOv, .gate prev line => by
      obtain ⟨ih_env, ih_lines⟩ := b2SimplifyProgramOv_no_input0_aux_1043_46 (fun v => gateOv v.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMapTrue0_1043_46 (fun v => gateOv v.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          dsimp only
          refine ⟨fun w neg a hw => ?_, ih_lines⟩
          cases w with
          | input i => exact ih_env (.input i) neg a hw
          | gate u =>
              cases u using Fin.lastCases with
              | last => simp [b2WireLastCases] at hw
              | cast u' => exact ih_env (.gate u') neg a (by simpa [b2WireLastCases] using hw)
      | none =>
          dsimp only
          cases hsim : b2SimplifyGate prevS.env line with
          | elim val =>
              dsimp only
              have hval : ∀ neg a, val = .wire neg (.input a) → 1 ≤ a.val := by
                unfold b2SimplifyGate at hsim
                cases hl : prevS.env line.left with
                | const c₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ => simp [hl, hr] at hsim; subst hsim; intro _ _ h; cases h
                    | wire neg₂ w₂ =>
                        simp [hl, hr] at hsim; subst hsim
                        exact b2SymUnary_no_input0_1043_46 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
                | wire neg₁ w₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ =>
                        simp [hl, hr] at hsim; subst hsim
                        exact b2SymUnary_no_input0_1043_46 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                    | wire neg₂ w₂ =>
                        simp only [hl, hr] at hsim
                        split_ifs at hsim
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_1043_46 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_1043_46 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_1043_46 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
              refine ⟨fun w neg a hw => ?_, ih_lines⟩
              cases w with
              | input i => exact ih_env (.input i) neg a (by simpa [b2WireLastCases] using hw)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last => exact hval neg a (by simpa [b2WireLastCases] using hw)
                  | cast u' => exact ih_env (.gate u') neg a (by simpa [b2WireLastCases] using hw)
          | keep line' =>
              dsimp only
              have hline' : (∀ a, line'.left = .input a → 1 ≤ a.val) ∧
                  (∀ a, line'.right = .input a → 1 ≤ a.val) := by
                unfold b2SimplifyGate at hsim
                cases hl : prevS.env line.left with
                | const _ => cases hr : prevS.env line.right <;> simp [hl, hr] at hsim
                | wire neg₁ w₁ =>
                    cases hr : prevS.env line.right with
                    | const _ => simp [hl, hr] at hsim
                    | wire neg₂ w₂ =>
                        simp only [hl, hr] at hsim
                        split_ifs at hsim
                        injection hsim with hk; subst hk
                        exact ⟨fun a ha => ih_env line.left neg₁ a (by dsimp only at ha; rw [hl, ha]),
                               fun a ha => ih_env line.right neg₂ a (by dsimp only at ha; rw [hr, ha])⟩
              refine ⟨fun w neg a hw => ?_, fun u => ?_⟩
              · cases w with
                | input i =>
                    have hw' : (prevS.env (.input i)).castSucc = .wire neg (.input a) := by
                      simpa [b2WireLastCases] using hw
                    cases hprev : prevS.env (.input i) with
                    | const _ => rw [hprev] at hw'; cases hw'
                    | wire n₀ w₀ =>
                        rw [hprev] at hw'
                        cases w₀ with
                        | gate _ => cases hw'
                        | input a₀ =>
                            simp [B2SymWire.castSucc, B2Wire.castSucc] at hw'
                            exact ih_env (.input i) n₀ a (by rw [hprev, hw'.2])
                | gate u =>
                    cases u using Fin.lastCases with
                    | last => simp [b2WireLastCases] at hw
                    | cast u' =>
                        have hw' : (prevS.env (.gate u')).castSucc = .wire neg (.input a) := by
                          simpa [b2WireLastCases] using hw
                        cases hprev : prevS.env (.gate u') with
                        | const _ => rw [hprev] at hw'; cases hw'
                        | wire n₀ w₀ =>
                            rw [hprev] at hw'
                            cases w₀ with
                            | gate _ => cases hw'
                            | input a₀ =>
                                simp [B2SymWire.castSucc, B2Wire.castSucc] at hw'
                                exact ih_env (.gate u') n₀ a (by rw [hprev, hw'.2])
              · cases u using Fin.lastCases with
                | last =>
                    simp only [B2Program.lines_gate_last, B2Gate.mapWires]
                    constructor
                    · intro a ha
                      cases hL : line'.left with
                      | gate _ => rw [hL] at ha; cases ha
                      | input a₀ =>
                          rw [hL, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                          exact hline'.1 a₀ hL
                    · intro a ha
                      cases hR : line'.right with
                      | gate _ => rw [hR] at ha; cases ha
                      | input a₀ =>
                          rw [hR, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                          exact hline'.2 a₀ hR
                | cast u' =>
                    simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                    constructor
                    · intro a ha
                      cases hL : (prevS.program.lines u').left with
                      | gate _ => rw [hL] at ha; cases ha
                      | input a₀ =>
                          rw [hL, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                          exact (ih_lines u').1 a₀ hL
                    · intro a ha
                      cases hR : (prevS.program.lines u').right with
                      | gate _ => rw [hR] at ha; cases ha
                      | input a₀ =>
                          rw [hR, B2Wire.castSucc] at ha; injection ha with ha'; subst ha'
                          exact (ih_lines u').2 a₀ hR

private def symEnv1043_46 {g s : ℕ} (env : B2Wire 1043 g → B2SymWire 1043 s) :
    B2SymWire 1043 g → B2SymWire 1043 s
  | .const c => .const c
  | .wire neg w =>
      match env w with
      | .const c => .const (xor neg c)
      | .wire neg' w' => .wire (xor neg neg') w'

private lemma symEnv1043_46_eval {g s : ℕ} (P : B2Program 1043 g) (Q : B2Program 1043 s)
    (env : B2Wire 1043 g → B2SymWire 1043 s) (xb : Fin 1043 → Bool)
    (hsound : ∀ w, (env w).eval Q xb = P.trace xb w) (sw : B2SymWire 1043 g) :
    (symEnv1043_46 env sw).eval Q xb = sw.eval P xb := by
  cases sw with
  | const _ => rfl
  | wire neg w =>
      unfold symEnv1043_46
      have h := hsound w
      cases he : env w with
      | const c => rw [he, B2SymWire.eval] at h; simp only [he, B2SymWire.eval, ← h]
      | wire neg' w' =>
          rw [he, B2SymWire.eval] at h; simp only [he, B2SymWire.eval, ← h]
          cases neg <;> cases neg' <;> cases Q.trace xb w' <;> rfl

private lemma encodeP521Point_bit0_true_of_ne_zero_46 {x : ZMod p521_n} (hx : x ≠ 0) :
    encodeP521Point (zmodSMul p521_n x p521_G) ⟨0, by decide⟩ = true := by
  have hP := p521_zmodSMul_ne_zero_of_ne_zero hx
  cases h : zmodSMul p521_n x p521_G with
  | zero => exact absurd h hP
  | some _ _ _ => simp [encodeP521Point, encodeAffinePoint]

/-- **HEADLINE 46I — New Repository Record: Unrestricted Full-16-Gate `B₂` Gate Count on
Literal `NIST P-521` ECDLP (`1,041 ≤ C.size` & `519 ≤ C.nonlinearGateCount` on `SolvesP521ExactB2`):**
Holds with **ZERO restriction on `XOR`/`XNOR` gates** (`C.linearGateCount` arbitrary!), jumping
`+780` gates past the prior `261`-gate trivial fan-in bound on unrestricted `SolvesP521ExactB2`! -/
theorem p521_exact_b2_size_ge_1041 (C : B2Circuit 1043 521) (hC : SolvesP521ExactB2 C) :
    1041 ≤ C.size ∧ 519 ≤ C.nonlinearGateCount := by
  classical
  have hC_nl : 519 ≤ C.nonlinearGateCount := p521_exact_b2_nonlinear_ge_519 C hC
  refine ⟨?_, hC_nl⟩
  let P := C.program
  let outs : Fin 521 → B2SymWire 1043 C.size := fun j => .wire false (C.outputs j)
  let SN := b2SimplifyProgram inMapTrue0_1043_46 P
  let e : ℕ := SN.eliminated.card
  have hsz_eq : SN.size + e = C.size :=
    b2SimplifyProgramOv_size_add_eliminated inMapTrue0_1043_46 (fun _ => none) P
  have hnl_SN : 519 ≤ SN.program.nonlinearGateCount + e := by
    have h1 := b2SimplifyProgramOv_nonlinear_add_eliminated inMapTrue0_1043_46 (fun _ => none) P
    have h2 : (P.nonlinearGates ∩ SN.eliminated).card ≤ e :=
      Finset.card_le_card Finset.inter_subset_right
    unfold B2Circuit.nonlinearGateCount at hC_nl
    change 519 ≤ P.nonlinearGateCount at hC_nl
    change SN.program.nonlinearGateCount + (P.nonlinearGates ∩ SN.eliminated).card = P.nonlinearGateCount at h1
    omega
  have hnorm : ∀ u : Fin SN.size,
      (SN.program.lines u).left ≠ (SN.program.lines u).right ∧
      isEssentialB2Op (SN.program.lines u).op = true :=
    b2SimplifyProgramOv_normalized inMapTrue0_1043_46 (fun _ => none) P
  have hno0 := b2SimplifyProgramOv_no_input0_aux_1043_46 (fun _ => none) P
  have hsound_x : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      (symEnv1043_46 SN.env (outs j)).eval SN.program
        (encodeP521Point (zmodSMul p521_n x p521_G)) =
        C.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j := by
    intro x hx j
    have hout_eq : (outs j).eval P (encodeP521Point (zmodSMul p521_n x p521_G)) =
        C.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j := by
      simp [P, outs, B2SymWire.eval, B2Circuit.eval]
    rw [← hout_eq]
    refine symEnv1043_46_eval P SN.program SN.env _ (fun w => ?_) (outs j)
    have h := b2SimplifyProgramOv_sound inMapTrue0_1043_46 (fun _ => none) P
      (encodeP521Point (zmodSMul p521_n x p521_G)) (fun _ _ h => by cases h) w
    have hmap : (fun i => (inMapTrue0_1043_46 i).eval .empty
        (encodeP521Point (zmodSMul p521_n x p521_G))) =
        encodeP521Point (zmodSMul p521_n x p521_G) := by
      funext i; unfold inMapTrue0_1043_46
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
        subst hi'
        simpa [B2SymWire.eval] using (encodeP521Point_bit0_true_of_ne_zero_46 hx).symm
      · simp [hi, B2SymWire.eval, B2Program.trace]
    rwa [hmap] at h
  have hout_gate : ∀ j : Fin 521, ∃ (neg : Bool) (u : Fin SN.size),
      symEnv1043_46 SN.env (outs j) = .wire neg (.gate u) := by
    intro j
    cases h : symEnv1043_46 SN.env (outs j) with
    | const c =>
        exfalso
        obtain ⟨k, hlo, hhi, hkj, _, _⟩ :=
          p521_exact_all_octants j ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (!c) false false
        have hs := hsound_x (k : ZMod p521_n) (zmod_p521_ne_zero_of_unique_range_46 hlo hhi) j
        rw [h, B2SymWire.eval, exact_b2_eval_at_unique_46 C hC hlo hhi j, hkj] at hs
        cases c <;> exact Bool.noConfusion hs
    | wire neg w =>
        cases w with
        | gate u => exact ⟨neg, u, rfl⟩
        | input a =>
            exfalso
            by_cases ha0 : a.val = 0
            · have ha' : a = ⟨0, by decide⟩ := Fin.ext ha0
              obtain ⟨k, hlo, hhi, hkj, _, _⟩ :=
                p521_exact_all_octants j ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (!(xor neg true)) false false
              have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
              have hs := hsound_x (k : ZMod p521_n) hne0 j
              rw [h, B2SymWire.eval, B2Program.trace_input, ha',
                encodeP521Point_bit0_true_of_ne_zero_46 hne0,
                exact_b2_eval_at_unique_46 C hC hlo hhi j, hkj] at hs
              cases neg <;> exact Bool.noConfusion hs
            · let a' : Fin 1042 := ⟨a.val - 1, by omega⟩
              let d' : Fin 1042 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
              have had : a' ≠ d' := by
                intro h'; have hv := congrArg Fin.val h'; by_cases h0 : a'.val = 0 <;> simp [d', h0] at hv
              have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 1043) = a := Fin.ext (by dsimp [a']; omega)
              obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ :=
                p521_exact_all_octants j a' d' had (!(xor neg false)) false false
              rw [ha_eq] at hxa
              have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
              have hs := hsound_x (k : ZMod p521_n) hne0 j
              rw [h, B2SymWire.eval, B2Program.trace_input, hxa,
                exact_b2_eval_at_unique_46 C hC hlo hhi j, hkj] at hs
              cases neg <;> exact Bool.noConfusion hs
  choose neg gOut hgOut using hout_gate
  have htrace_out : ∀ (x : ZMod p521_n), x ≠ 0 → ∀ j : Fin 521,
      SN.program.trace (encodeP521Point (zmodSMul p521_n x p521_G)) (.gate (gOut j)) =
        xor (neg j) (C.eval (encodeP521Point (zmodSMul p521_n x p521_G)) j) := by
    intro x hx j
    have h := hsound_x x hx j
    rw [hgOut j, B2SymWire.eval] at h
    exact (bool_xor_eq_iff (neg j) _ _).mp h
  have hginj : Function.Injective gOut := by
    intro j₁ j₂ heq
    by_contra hne
    obtain ⟨k, hlo, hhi, h1, h2⟩ := p521_exact_all4_output_pair j₁ j₂ hne false (!(xor (neg j₁) (neg j₂)))
    have hne0 := zmod_p521_ne_zero_of_unique_range_46 hlo hhi
    have ht1 := htrace_out (k : ZMod p521_n) hne0 j₁
    have ht2 := htrace_out (k : ZMod p521_n) hne0 j₂
    rw [heq] at ht1
    have h3 := ht1.symm.trans ht2
    rw [exact_b2_eval_at_unique_46 C hC hlo hhi j₁,
        exact_b2_eval_at_unique_46 C hC hlo hhi j₂, h1, h2] at h3
    cases hn1 : neg j₁ <;> cases hn2 : neg j₂ <;> simp [hn1, hn2] at h3
  let O : Finset (Fin SN.size) := Finset.univ.image gOut
  have hO_card : O.card = 521 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hsz521 : 521 ≤ SN.size := by
    have := Finset.card_le_univ O; rw [hO_card, Fintype.card_fin] at this; exact this
  have hI_card : (Finset.univ \ O).card = SN.size - 521 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hO_card]
  have h520 := b2_exact_simplified_core_46 C hC SN.program e neg gOut hnl_SN hnorm hno0.2 htrace_out
  change 520 ≤ (Finset.univ \ O).card + e at h520
  rw [hI_card] at h520
  omega

end Section3MultiOutputECDLP


/-! ============================================================================
## Section 4: Master Export (`P521Shield46Suite` & `p521_shield46_suite`)
============================================================================ -/

section Section4MasterSuite

set_option exponentiation.threshold 522

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521SingleKeyExpTC0AndLsbFloor
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521GateElimBeyond782Floor
open RhoFloor.P521GateWallBreakthrough

/-- **Shield 46 Master Suite on Literal `NIST P-521` (`p521_p = 2^521 - 1`, Prime Order `p521_n`):**
Bundles every unconditional Shield 46 breakthrough strictly surpassing Shield 43:
1. **Single-Output `isValidP521XBool521` (`521 → 1`):**
   * `HasAllQ23DownTo40 285 isValidP521XBool521` (`236` `Q_{2,3}` levels, `+97` past Shield 43's `382`/`139` levels)
   * `IsKMixed521 238 isValidP521XBool521` (`2^{238}` distinct subfunctions, `+97` past Shield 43's `141`)
   * Full 16-gate `B₂`: **`757 ≤ C.size`**, `1,986 ≤ b2CircuitWeighted32_40 C`, **`2,979 ≤ C.weightedSize`** (`+97` gates past Shield 43's `660`)
   * Codimension-`≤ 60` (`460`-dimensional) affine disperser on `isValidP521XNat ∘ bitDecode` (`+13` codimensions past Shield 43's `47`)
   * Zero-linear `B₂`: **`1,112 ≤ C.size`** (`+313` past Shield 43's `799`, `+70` past `2n = 1,042`)
   * Raw `Cslib` `U₂`: **`1,112 ≤ binaryGateCount C`** and **`1,121 ≤ C.size`** (`+313` past Shield 43's `799`/`808`, `+70`/`+79` past `2n = 1,042`!)
   * Sharp Razborov–Rudich non-naturality of `IsXorShiftedP521XPred521` at **`s = 1,111`** (`IsUseful ... 1111`, `≤ 2^521` truth tables, `¬ IsNaturalProperty ... 1 (2^521) t 1111` for all `t`)
2. **Multi-Output `NIST P-521` ECDLP (`1043 → 521`):**
   * Valid-curve-point horizontal-line monotone Markov `NOT`-gate lower bound **`1 ≤ notGateCount C`** and stacked raw `Cslib` `U₂` total size **`1,565 ≤ C.size`** on canonical `521`-bit `NIST P-521` ECDLP (`SolvesP521CanonicalNonzero` & `SolvesP521Canonical`, strictly past Shield 43's `1,564`!)
   * New repository record (unrestricted B₂ under the `SolvesP521ExactB2` promise, `XOR`/`XNOR` allowed): multiplicative complexity **`519 ≤ C.nonlinearGateCount`** and total gate floor **`1,041 ≤ C.size`** on `SolvesP521ExactB2`! -/
def P521Shield46Suite : Prop :=
  -- 1A. Burgess–Weil 236-level Q_{2,3} & 238-mixed subfunction distinctness
  HasAllQ23DownTo40 285 isValidP521XBool521 ∧
  IsKMixed521 238 isValidP521XBool521 ∧
  -- 1B. Full 16-gate B₂ 757 <= C.size on isValidP521XBool521
  (∀ (b : Bool) (C : B2Circuit 521 1),
    (∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) →
    757 ≤ C.size ∧ 1986 ≤ b2CircuitWeighted32_40 C ∧ 2979 ≤ C.weightedSize) ∧
  -- 1C. 460-dimensional (codimension <= 60) affine disperser
  (∀ {c : ℕ}, c ≤ 60 → ∀ (H : Fin c → (Fin 520 → Bool)) (rhs : Fin c → ZMod 2),
    (∃ x : Fin 520 → Bool, ∀ r : Fin c, bitInner (H r) x = rhs r) →
    ∃ x y : Fin 520 → Bool,
      (∀ r : Fin c, bitInner (H r) x = rhs r) ∧
      (∀ r : Fin c, bitInner (H r) y = rhs r) ∧
      isValidP521XNat (bitDecode x) ≠ isValidP521XNat (bitDecode y)) ∧
  -- 2A. Zero-linear B₂ 1,112 <= C.size & Raw Cslib U₂ 1,112 <= binaryGateCount C & 1,121 <= C.size
  (∀ (b : Bool) (C : B2Circuit 521 1),
    C.linearGateCount = 0 →
    (∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) →
    1112 ≤ C.size) ∧
  (∀ C : BoolCircuit 521 1,
    (∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 x) →
    1112 ≤ binaryGateCount C ∧ 1121 ≤ C.size) ∧
  -- 2B. Sharp Razborov–Rudich non-naturality at s = 1,111
  (IsXorShiftedP521XPred521 isValidP521XBool521 ∧
   NaturalProofs.IsUseful IsXorShiftedP521XPred521 1111 ∧
   (∀ t : ℕ, ¬ NaturalProofs.IsNaturalProperty IsXorShiftedP521XPred521 1 (2 ^ 521) t 1111)) ∧
  -- 3A. Multi-output P-521 ECDLP valid-curve-point Markov NOT >= 1 & 1,565 <= C.size
  (∀ C : BoolCircuit 1043 521, SolvesP521CanonicalNonzero C →
    1 ≤ notGateCount C ∧ 1564 ≤ binaryGateCount C ∧ 1565 ≤ C.size) ∧
  (∀ C : BoolCircuit 1043 521, SolvesP521Canonical C →
    1 ≤ notGateCount C ∧ 1564 ≤ binaryGateCount C ∧ 1565 ≤ C.size) ∧
  -- 3B. Unrestricted full-16-gate B₂ 1,041 <= C.size & 519 <= C.nonlinearGateCount on SolvesP521ExactB2
  (∀ C : B2Circuit 1043 521, SolvesP521ExactB2 C →
    1041 ≤ C.size ∧ 519 ≤ C.nonlinearGateCount)

/-- **Master Theorem (`p521_shield46_suite`):** Unconditional proof of `P521Shield46Suite`. -/
theorem p521_shield46_suite : P521Shield46Suite :=
  ⟨p521_isValidP521X_hasAllQ23DownTo_285,
   p521_isValidP521X_isKMixed_238,
   p521_isValidP521X_b2_size_ge_757,
   fun hc H rhs hne => p521_isValidX_affineDisperser_460 hc H rhs hne,
   p521_isValidP521X_b2_noLinear_size_ge_1112,
   fun C hC => ⟨p521_isValidP521X_u2_binaryGateCount_ge_1112 C hC,
                p521_isValidP521X_u2_size_ge_1121 C hC⟩,
   ⟨isValidP521XBool521_mem_xorShiftedFamily,
    xorShiftedP521XFamily_isUseful_1111,
    xorShiftedP521XFamily_not_natural_1111⟩,
   fun C hC => ⟨p521_canonicalNonzero_u2_notGateCount_ge_1 C hC,
                p521_exactNonzero_u2_binaryGateCount_ge_1564 C hC.toExactNonzero,
                p521_canonicalNonzero_u2_size_ge_1565 C hC⟩,
   fun C hC => ⟨p521_canonical_u2_notGateCount_ge_1 C hC,
                p521_exact_u2_binaryGateCount_ge_1564 C hC.toExact,
                p521_canonical_u2_size_ge_1565 C hC⟩,
   p521_exact_b2_size_ge_1041⟩

end Section4MasterSuite

end RhoFloor.P521SingleOutputBeyond2nFloor
