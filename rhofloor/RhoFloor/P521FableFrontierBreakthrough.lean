module

public import RhoFloor.P521SingleOutputBeyond2nFloor
public import RhoFloor.P521SingleOutputU2Engine

/-!
# Shield 50 — Burgess–Weil Subcube Threshold `k = 280` (Non-Dyadic `168`-th Moment) and the Resulting Single-Output `NIST P-521` Records: `HasAllQ23DownTo40 282`, `IsKMixed521 241`, Full-`B₂` `760`, Raw `Cslib` `U₂` `1,120` Binary / `1,129` Total

This 100% unconditional Lean 4 module pushes the single-output `isValidP521XBool521` (`521 → 1`)
records of Shield 46 (`RhoFloor.P521SingleOutputBeyond2nFloor`) on literal `NIST P-521`
(`p521_p = 2^521 - 1`, `y² = x³ - 3x + p521_b`) strictly further along the Burgess–Weil axis.

## What is genuinely new

1. **Section 1 — Burgess–Weil subcube non-collision at `k = 280` (Shield 46: `k = 283`).**
   `p521_isValidP521XBool521_subcube_shift_ne_280`: for EVERY `280`-bit subcube and EVERY pair of
   distinct backgrounds on the other `241` bits, the two restrictions of `isValidP521XBool521` differ.
   The dyadic `2^7 = 128`-th moment Cauchy–Schwarz tower of Shield 46 is replaced by the
   **non-dyadic `168`-th power-mean (Jensen) inequality** (`pow_even_sum_le_card_pow_mul_sum_pow`),
   the subcube is split `(9, 271)` instead of `(10, 273)`, the even-multiplicity tuples are counted by
   `(2·84 - 1)!! < 2^{501}`, the odd ones by the degree-`1008` shifted-cubic Weil bound
   `1008·√p < (7/10)·2^{271}`, and the margin is closed by an exact Bernoulli inequality
   (`117/160 < 3/4`) instead of the crude `(1 - ε)^{128} ≥ 1/2` slack.
   *Honest limit:* an exhaustive scan of `(m, k_A, k_B)` shows `k = 280` is the floor of THIS
   moment/Weil method (the Weil term forces `2^{k_B} > 12m·√p`, i.e. `k_B ≥ 271` for every `m ≥ 61`,
   and the even-tuple term forces `k_A ≥ 9`); `k = 279` is not reachable without a genuinely new idea
   beyond the `√p` barrier.
2. **Section 1.5 — Downstream structural records (`+3` levels each):**
   `HasAllQ23DownTo40 282` (`239` levels), `IsKMixed521 241` (`2^{241}` pairwise-distinct
   subfunctions on every `280`-bit subcube), full 16-gate `B₂` `760 ≤ C.size`
   (`1,998 ≤ b2CircuitWeighted32_40 C`, `2,997 ≤ C.weightedSize`).
3. **Section 2 — The all-AND `3.5`-gates/step `U₂` engine re-based at dimension `282`.**
   Shield 46's engine (normalization `N1`–`N3`, bipartite double counting, Case `B3D` 7-for-2
   fallback) is re-derived verbatim here — every engine lemma is `private` in Shield 46 and its base
   dimension `285` is hard-wired — so that the three new Burgess–Weil levels feed the induction:
   `7·(U.card - 282) + 566 ≤ 2·C.size` on every subcube of dimension `≥ 282`, hence
   zero-linear `B₂` **`1,120 ≤ C.size`**, raw `Cslib` `U₂` **`1,120 ≤ binaryGateCount C`** and
   **`1,129 ≤ C.size`** (Shield 46: `1,112` / `1,121`), and Razborov–Rudich non-naturality of the
   XOR-shifted family at **`s = 1,119`** (Shield 46: `1,111`).
   *Honest assessment of the engine rate:* Case `B3D` (`g₀ = AND(x,y)`, `fanout(x) = fanout(y) = 2`,
   `fanout(g₀) = fanout(g₁) = fanout(g₂) = 1`, all controlling values anti-aligned) is consistent with
   `k`-mixedness, so no single-step analysis can beat `3.5` gates per eliminated variable; the
   amortised (Lachish–Raz / Iwama–Morizumi-style) potentials that reach `4.5n`–`5n` asymptotically pay
   `Θ(#remaining variables) ≈ 282` at the base, which at `n = 521` cancels their gain. The records
   below are therefore the exact output of the sharpest unconditional Weil-threshold combined with
   the best single-step engine, stated without overclaim.
4. **Section 3 — Master export** `P521Shield50Suite` / `p521_shield50_suite`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option Elab.async false
set_option exponentiation.threshold 40000

namespace RhoFloor.P521FableFrontierBreakthrough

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
open RhoFloor.P521SingleOutputBeyond2nFloor

/-! ============================================================================
## Section 1: Non-Dyadic `168`-th Moment Burgess–Weil Subcube Engine (`k = 280`),
`HasAllQ23DownTo40 282`, `IsKMixed521 241`, & Full-`B₂` `760 ≤ C.size` on Literal `NIST P-521`
============================================================================ -/

section Section1BurgessWeil280

/-! ### 1.1 Odd-Multiplicity Cancellation, `(1 + X^δ)` Shift Kernel, & Shifted-Cubic Weil Bound
(re-derived locally: Shield 46 keeps these lemmas `private`) -/

/-- Local copy of Shield 46's real-valued quadratic character `(p521CubicPoly.eval x / p521_p)`.
Re-declared here (definitionally identical to `p521ChiR50`) because `simp`/`dsimp` on the *imported*
exposed constant hits `maxRecDepth` in this module; nothing in the public statements depends on it. -/
noncomputable def p521ChiR50 (x : ZMod p521_p) : ℝ :=
  (quadraticChar (ZMod p521_p) (p521CubicPoly.eval x) : ℝ)

private lemma p521CubicPoly_eval_ne_zero (x : ZMod p521_p) :
    p521CubicPoly.eval x ≠ 0 := by
  rw [p521CubicPoly_eval]
  have h := p521_cubic_ne_zero x
  intro h0
  apply h
  linear_combination h0

private lemma p521ChiR50_mul_self (x : ZMod p521_p) :
    p521ChiR50 x * p521ChiR50 x = 1 := by
  unfold p521ChiR50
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
    (∑ w : ZMod p521_p, ∏ j : Fin k, (p521ChiR50 (w + f j) * p521ChiR50 (w + f j + δ))) ≤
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
      (∏ j : Fin k, (p521ChiR50 (w + f j) * p521ChiR50 (w + f j + δ))) =
      (quadraticChar (ZMod p521_p) (Q.eval w) : ℝ) := by
    intro w
    have h1 : (∏ j : Fin k, (p521ChiR50 (w + f j) * p521ChiR50 (w + f j + δ))) =
        (Z.map (fun c => p521ChiR50 (w + c))).prod := by
      have hgen : ∀ l : List (ZMod p521_p),
          (l.map (fun y => p521ChiR50 (w + y) * p521ChiR50 (w + y + δ))).prod =
          ((l.flatMap (fun y => [y, y + δ])).map (fun c => p521ChiR50 (w + c))).prod := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
            change (p521ChiR50 (w + a) * p521ChiR50 (w + a + δ)) *
                (t.map (fun y => p521ChiR50 (w + y) * p521ChiR50 (w + y + δ))).prod =
              p521ChiR50 (w + a) * (p521ChiR50 (w + (a + δ)) *
                ((t.flatMap (fun y => [y, y + δ])).map (fun c => p521ChiR50 (w + c))).prod)
            rw [ih, ← add_assoc, mul_assoc]
      rw [← hgen Y]
      simp only [Y, List.map_ofFn, List.prod_ofFn]; rfl
    rw [h1, prod_map_eq_prod_oddFinset (fun c => p521ChiR50 (w + c))
      (fun c => p521ChiR50_mul_self (w + c)) Z]
    change ∏ c ∈ S, p521ChiR50 (w + c) = _
    rw [← Finset.mul_prod_erase S (fun c => p521ChiR50 (w + c)) hc₀,
      prod_finset_eq_prod_map_toList (S.erase c₀)]
    change p521ChiR50 (w + c₀) * (L.map (fun c => p521ChiR50 (w + c))).prod = _
    have hshift_chi : ∀ c : ZMod p521_p,
        p521ChiR50 (w + c) = (quadraticChar (ZMod p521_p) ((p521ShiftCubic c).eval w) : ℝ) := by
      intro c
      unfold p521ChiR50 p521ShiftCubic
      rw [eval_comp, eval_add, eval_X, eval_C]
    have hL_eval : ∀ l : List (ZMod p521_p),
        (l.map (fun c => p521ChiR50 (w + c))).prod =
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

private lemma doubleFact_84_lt : doubleFact 84 < 2 ^ 501 := by decide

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


/-! ### 1.3 Non-Dyadic Power-Mean Inequality, Symbolic Moment Engine, Bernoulli Margin -/

/-- **Non-dyadic even power-mean (Jensen) inequality:** for every `m ≥ 1` and every real-valued
`f` on a finite set `s`, `(∑ f)^(2m) ≤ |s|^(2m - 1) · ∑ f^(2m)`. This replaces Shield 46's dyadic
Cauchy–Schwarz tower (exponents `2^d` only) and unlocks the `m = 84` (`2m = 168`) moment. -/
private lemma pow_even_sum_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α) (f : α → ℝ)
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ x ∈ s, f x) ^ (2 * m) ≤ (s.card : ℝ) ^ (2 * m - 1) * ∑ x ∈ s, (f x) ^ (2 * m) := by
  have heven : Even (2 * m) := even_two_mul m
  have h1 : (∑ x ∈ s, f x) ^ (2 * m) = |∑ x ∈ s, f x| ^ (2 * m) := (heven.pow_abs _).symm
  have h2 : |∑ x ∈ s, f x| ^ (2 * m) ≤ (∑ x ∈ s, |f x|) ^ (2 * m) :=
    pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) _
  have h3 : (∑ x ∈ s, |f x|) ^ (2 * m) ≤ (s.card : ℝ) ^ (2 * m - 1) * ∑ x ∈ s, |f x| ^ (2 * m) := by
    obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp
    · have hpm := pow_sum_div_card_le_sum_pow (s := s) (f := fun x => |f x|)
        (fun x _ => abs_nonneg _) n
      have hcard_pos : (0 : ℝ) < (s.card : ℝ) ^ n := by
        have : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
        positivity
      rw [div_le_iff₀ hcard_pos] at hpm
      exact hpm.trans_eq (mul_comm _ _)
  have h4 : ∀ x, |f x| ^ (2 * m) = (f x) ^ (2 * m) := fun x => heven.pow_abs (f x)
  simp_rw [h4] at h3
  calc (∑ x ∈ s, f x) ^ (2 * m) = |∑ x ∈ s, f x| ^ (2 * m) := h1
    _ ≤ (∑ x ∈ s, |f x|) ^ (2 * m) := h2
    _ ≤ (s.card : ℝ) ^ (2 * m - 1) * ∑ x ∈ s, (f x) ^ (2 * m) := h3

/-- **Exact Bernoulli margin:** `(1 - ε)^n ≥ 1 - n·ε` for `0 ≤ ε ≤ 1` (from Mathlib's
`one_add_mul_le_pow`), replacing Shield 46's crude `(1 - ε)^{2^d} ≥ 1/2` slack. -/
private lemma one_sub_mul_le_pow_one_sub (ε : ℝ) (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
  have h := one_add_mul_le_pow (a := -ε) (by linarith) n
  have h1 : (1 : ℝ) + -ε = 1 - ε := by ring
  have h2 : (1 : ℝ) + (n : ℝ) * (-ε) = 1 - (n : ℝ) * ε := by ring
  rw [h1, h2] at h
  exact h


private lemma symbolic_even_moment_fp_le {α : Type*} [Fintype α] [DecidableEq α]
    (m : ℕ) (hm_lt : 2 * m < p521_p)
    {Δ : ZMod p521_p} (hΔ : Δ ≠ 0)
    (φ : α → ZMod p521_p) (hφ_inj : Function.Injective φ) :
    (∑ w : ZMod p521_p,
      (∑ a : α, p521ChiR50 (w + φ a) * p521ChiR50 ((w + φ a) + Δ)) ^ (2 * m)) ≤
    (doubleFact m : ℝ) * ((Fintype.card α : ℝ) ^ m) * (p521_p : ℝ) +
      ((Fintype.card α : ℝ) ^ (2 * m)) * (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ)) := by
  let gPair : ZMod p521_p → ℝ := fun w => p521ChiR50 w * p521ChiR50 (w + Δ)
  have hgPair_abs : ∀ w : ZMod p521_p, |gPair w| ≤ 1 := by
    intro w
    have hsq : |gPair w| ^ 2 = 1 := by
      rw [sq_abs, sq]; dsimp [gPair]
      calc (p521ChiR50 w * p521ChiR50 (w + Δ)) * (p521ChiR50 w * p521ChiR50 (w + Δ))
          = (p521ChiR50 w * p521ChiR50 w) * (p521ChiR50 (w + Δ) * p521ChiR50 (w + Δ)) := by ring
        _ = 1 := by rw [p521ChiR50_mul_self, p521ChiR50_mul_self, mul_one]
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


/-- **Sharp `k = 280` Burgess–Weil Margin (`m = 84`, Subcube Split `(9, 271)`, `117/160 < 3/4`):**
`(2^{271})^{167} · ((2·84 - 1)!! · 2^{9·84} · p + 2^{9·168} · 1008 · √p) < (2^{280} - 16)^{168}` on
literal `NIST P-521`. The Weil term is `< (7/10)·2^{1783}`, the even-tuple term `< (1/32)·2^{1783}`,
and the right-hand side is `≥ (3/4)·2^{47040}` by exact Bernoulli. -/
private lemma burgess_margin_280 :
    ((2 : ℝ) ^ 271) ^ (2 * 84 - 1) *
      ((doubleFact 84 : ℝ) * ((2 : ℝ) ^ 9) ^ 84 * (p521_p : ℝ) +
        ((2 : ℝ) ^ 9) ^ (2 * 84) * (((12 * 84 : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ))) <
      ((2 : ℝ) ^ 280 - 16) ^ (2 * 84) := by
  have hdf : (doubleFact 84 : ℝ) < (2 : ℝ) ^ 501 := by exact_mod_cast doubleFact_84_lt
  have hp_lt : (p521_p : ℝ) < (2 : ℝ) ^ 521 := by exact_mod_cast p521_p_lt_two_pow_521
  have hp_nn : (0 : ℝ) ≤ (p521_p : ℝ) := Nat.cast_nonneg _
  have h1008_eq : ((12 * 84 : ℕ) : ℝ) = 1008 := by norm_num
  rw [h1008_eq, ← pow_mul, ← pow_mul, ← pow_mul]
  have he1 : 271 * (2 * 84 - 1) = 45257 := by norm_num
  have he2 : 9 * 84 = 756 := by norm_num
  have he3 : 9 * (2 * 84) = 1512 := by norm_num
  rw [he1, he2, he3]
  -- Weil term: `1008 · √p < (7/10) · 2^271` since `1008² < (49/100) · 2^21`.
  have hweil_lt : (1008 : ℝ) * Real.sqrt (p521_p : ℝ) < (7 / 10 : ℝ) * (2 : ℝ) ^ 271 := by
    have hsq : ((1008 : ℝ) * Real.sqrt (p521_p : ℝ)) ^ 2 < ((7 / 10 : ℝ) * (2 : ℝ) ^ 271) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_nn, mul_pow, ← pow_mul]
      have h542 : (7 / 10 : ℝ) ^ 2 * (2 : ℝ) ^ (271 * 2) =
          ((7 / 10 : ℝ) ^ 2 * (2 : ℝ) ^ 21) * (2 : ℝ) ^ 521 := by
        rw [mul_assoc, ← pow_add]
      rw [h542]
      have hc : (1008 : ℝ) ^ 2 < (7 / 10 : ℝ) ^ 2 * (2 : ℝ) ^ 21 := by norm_num
      calc (1008 : ℝ) ^ 2 * (p521_p : ℝ) < (1008 : ℝ) ^ 2 * (2 : ℝ) ^ 521 :=
            mul_lt_mul_of_pos_left hp_lt (by norm_num)
        _ < ((7 / 10 : ℝ) ^ 2 * (2 : ℝ) ^ 21) * (2 : ℝ) ^ 521 :=
            mul_lt_mul_of_pos_right hc (by positivity)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  -- Even-tuple term: `(2·84-1)!! · 2^756 · p < 2^1778 = (1/32) · 2^1783`.
  have hdiag : (doubleFact 84 : ℝ) * (2 : ℝ) ^ 756 * (p521_p : ℝ) <
      (1 / 32 : ℝ) * (2 : ℝ) ^ 1783 := by
    have h1 : (doubleFact 84 : ℝ) * (2 : ℝ) ^ 756 < (2 : ℝ) ^ 501 * (2 : ℝ) ^ 756 :=
      mul_lt_mul_of_pos_right hdf (by positivity)
    have h2 : (doubleFact 84 : ℝ) * (2 : ℝ) ^ 756 * (p521_p : ℝ) <
        (2 : ℝ) ^ 501 * (2 : ℝ) ^ 756 * (2 : ℝ) ^ 521 :=
      mul_lt_mul'' h1 hp_lt (by positivity) hp_nn
    have h3 : (2 : ℝ) ^ 501 * (2 : ℝ) ^ 756 * (2 : ℝ) ^ 521 = (1 / 32 : ℝ) * (2 : ℝ) ^ 1783 := by
      rw [← pow_add, ← pow_add]
      have h5 : (2 : ℝ) ^ 1783 = (2 : ℝ) ^ 5 * (2 : ℝ) ^ 1778 := by rw [← pow_add]
      rw [h5, ← mul_assoc]
      norm_num
    exact h2.trans_eq h3
  have hoff : (2 : ℝ) ^ 1512 * ((1008 : ℝ) * Real.sqrt (p521_p : ℝ)) <
      (7 / 10 : ℝ) * (2 : ℝ) ^ 1783 := by
    calc (2 : ℝ) ^ 1512 * ((1008 : ℝ) * Real.sqrt (p521_p : ℝ))
        < (2 : ℝ) ^ 1512 * ((7 / 10 : ℝ) * (2 : ℝ) ^ 271) :=
          mul_lt_mul_of_pos_left hweil_lt (by positivity)
      _ = (7 / 10 : ℝ) * (2 : ℝ) ^ 1783 := by rw [mul_left_comm, ← pow_add]
  have hsum_lt : (doubleFact 84 : ℝ) * (2 : ℝ) ^ 756 * (p521_p : ℝ) +
      (2 : ℝ) ^ 1512 * ((1008 : ℝ) * Real.sqrt (p521_p : ℝ)) <
      (117 / 160 : ℝ) * (2 : ℝ) ^ 1783 := by
    have hsplit : (1 / 32 : ℝ) * (2 : ℝ) ^ 1783 + (7 / 10 : ℝ) * (2 : ℝ) ^ 1783 =
        (117 / 160 : ℝ) * (2 : ℝ) ^ 1783 := by ring
    linarith
  have hlhs_lt : (2 : ℝ) ^ 45257 *
      ((doubleFact 84 : ℝ) * (2 : ℝ) ^ 756 * (p521_p : ℝ) +
        (2 : ℝ) ^ 1512 * ((1008 : ℝ) * Real.sqrt (p521_p : ℝ))) <
      (117 / 160 : ℝ) * (2 : ℝ) ^ 47040 := by
    calc (2 : ℝ) ^ 45257 * ((doubleFact 84 : ℝ) * (2 : ℝ) ^ 756 * (p521_p : ℝ) +
          (2 : ℝ) ^ 1512 * ((1008 : ℝ) * Real.sqrt (p521_p : ℝ)))
        < (2 : ℝ) ^ 45257 * ((117 / 160 : ℝ) * (2 : ℝ) ^ 1783) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = (117 / 160 : ℝ) * (2 : ℝ) ^ 47040 := by rw [mul_left_comm, ← pow_add]
  -- Right-hand side via exact Bernoulli: `(2^280 - 16)^168 ≥ (3/4) · 2^47040`.
  have hrhs_ge : (3 / 4 : ℝ) * (2 : ℝ) ^ 47040 ≤ ((2 : ℝ) ^ 280 - 16) ^ (2 * 84) := by
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 16 / (2 : ℝ) ^ 280 := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have h280_ge : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 280 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hε_small : (168 : ℝ) * ε ≤ 1 / 4 := by
      rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
      have h16 : (168 : ℝ) * 16 * 4 ≤ (2 : ℝ) ^ 16 := by norm_num
      linarith
    have hε1 : ε ≤ 1 := by linarith
    have hbern := one_sub_mul_le_pow_one_sub ε hε0 hε1 (2 * 84)
    push_cast at hbern
    have h34 : (3 / 4 : ℝ) ≤ (1 - ε) ^ (2 * 84) := by linarith
    have hrew : (2 : ℝ) ^ 280 - 16 = (2 : ℝ) ^ 280 * (1 - ε) := by
      rw [hε]
      have hne : (2 : ℝ) ^ 280 ≠ 0 := by positivity
      field_simp
    rw [hrew, mul_pow, ← pow_mul]
    have hexp : 280 * (2 * 84) = 47040 := by norm_num
    rw [hexp]
    calc (3 / 4 : ℝ) * (2 : ℝ) ^ 47040 = (2 : ℝ) ^ 47040 * (3 / 4) := mul_comm _ _
      _ ≤ (2 : ℝ) ^ 47040 * (1 - ε) ^ (2 * 84) := mul_le_mul_of_nonneg_left h34 (by positivity)
  have hmid : (117 / 160 : ℝ) * (2 : ℝ) ^ 47040 < (3 / 4 : ℝ) * (2 : ℝ) ^ 47040 :=
    mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact hlhs_lt.trans (hmid.trans_le hrhs_ge)


/-! ### 1.4 Master `k = 280` Subcube Non-Collision Theorem on Literal `NIST P-521` -/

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

/-- **Master Non-Dyadic `168`-th Moment Burgess–Weil Subcube Non-Collision Theorem (`k = 280`,
`-3` Bits Below Shield 46's `k = 283`, `-100` Bits Below Shield 43's `380`):** For EVERY `280`-bit
subcube `S` of `{0,1}^{521}` and EVERY pair of distinct background assignments `c₁ ≠ c₂` on the
remaining `241` bits, the two restrictions of `isValidP521XBool521` to the subcube differ. The proof
splits the subcube `(9, 271)`, applies the `168`-th power-mean (Jensen) inequality instead of a
dyadic Cauchy–Schwarz tower, bounds the even-multiplicity tuples by `(2·84 - 1)!! < 2^{501}` and the
odd ones by the degree-`1008` shifted-cubic Weil bound `1008·√p < (7/10)·2^{271}`, and closes the
margin with an exact Bernoulli inequality (`117/160 < 3/4`). -/

theorem p521_isValidP521XBool521_subcube_shift_ne_280
    (S : Fin 521 → Bool)
    (hcard : (Finset.univ.filter fun j : Fin 521 => S j = true).card = 280)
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
  have hT_card : T.card = 280 := hcard
  have hex_false : ∃ j₀ : Fin 521, S j₀ = false := by
    have hlt_univ : T.card < (Finset.univ : Finset (Fin 521)).card := by
      rw [hT_card, Finset.card_univ, Fintype.card_fin]; decide
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    exact ⟨j₀, Bool.eq_false_iff.mpr fun ht => hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
  obtain ⟨j₀, hj₀_false⟩ := hex_false
  have hT_fintype : Fintype.card T = 280 := by rw [Fintype.card_coe, hT_card]
  let eT : Fin 280 ≃ T := (Fintype.equivFinOfCardEq hT_fintype).symm
  -- Direct parameterization over `Fin 280 → Bool` (zero `Finset (Fin 521 → Bool)`!)
  let mkZ : (Fin 280 → Bool) → (Fin 521 → Bool) := fun u j =>
    if hj : S j = true then u (eT.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) else false
  have hmkZ_false : ∀ (u : Fin 280 → Bool) (j : Fin 521), S j = false → mkZ u j = false := by
    intro u j hj; simp [mkZ, hj]
  have hmkZ_eT : ∀ (u : Fin 280 → Bool) (i : Fin 280), mkZ u (eT i).1 = u i := by
    intro u i
    have hSi : S (eT i).1 = true := (Finset.mem_filter.mp (eT i).2).2
    have hsub : (⟨(eT i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSi⟩⟩ : T) = eT i :=
      Subtype.ext rfl
    dsimp only [mkZ]
    simp only [hSi, ↓reduceDIte, hsub, Equiv.symm_apply_apply]
  have hmkZ_inj : Function.Injective mkZ := by
    intro u₁ u₂ heq; funext i
    rw [← hmkZ_eT u₁ i, ← hmkZ_eT u₂ i, heq]
  have hmkZ_zmod_inj : Function.Injective (fun u : Fin 280 → Bool => (decodeNat (mkZ u) : ZMod p521_p)) := by
    intro u₁ u₂ hEq
    have h1 := decodeNat_lt_p521_p_of_false_bit (mkZ u₁) (hmkZ_false u₁ j₀ hj₀_false)
    have h2 := decodeNat_lt_p521_p_of_false_bit (mkZ u₂) (hmkZ_false u₂ j₀ hj₀_false)
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hmkZ_inj ((@bitDecode_bijective_fin 521).1
      (Fin.ext hv : (⟨bitDecode (mkZ u₁), _⟩ : Fin (2 ^ 521)) = ⟨bitDecode (mkZ u₂), _⟩))
  let eSplit : (Fin 271 → Bool) × (Fin 9 → Bool) ≃ (Fin 280 → Bool) :=
    { toFun := fun p i => if h : i.val < 9 then p.2 ⟨i.val, h⟩ else p.1 ⟨i.val - 9, by omega⟩
      invFun := fun u => (fun k => u ⟨k.val + 9, by omega⟩, fun k => u ⟨k.val, by omega⟩)
      left_inv := fun ⟨v, y⟩ => by
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · have hnot : ¬ (k.val + 9 < 9) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg v (Fin.ext (by dsimp; omega))
        · have hlt : k.val < 9 := k.isLt
          simp only [hlt, ↓reduceDIte]
      right_inv := fun u => by
        funext i
        by_cases h : i.val < 9
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          exact congrArg u (Fin.ext (by dsimp; omega)) }
  let φA : (Fin 9 → Bool) → ZMod p521_p :=
    fun y => (decodeNat (mkZ (eSplit (fun _ => false, y))) : ZMod p521_p)
  let φB : (Fin 271 → Bool) → ZMod p521_p :=
    fun v => (decodeNat (mkZ (eSplit (v, fun _ => false))) : ZMod p521_p)
  have hφA_inj : Function.Injective φA := fun y₁ y₂ hEq => by
    have h := eSplit.injective (hmkZ_zmod_inj hEq)
    exact (Prod.mk.inj h).2
  have hφB_inj : Function.Injective φB := fun v₁ v₂ hEq => by
    have h := eSplit.injective (hmkZ_zmod_inj hEq)
    exact (Prod.mk.inj h).1
  have hsplit_dec : ∀ (v : Fin 271 → Bool) (y : Fin 9 → Bool),
      decodeNat (mkZ (eSplit (v, y))) =
        decodeNat (mkZ (eSplit (fun _ => false, y))) + decodeNat (mkZ (eSplit (v, fun _ => false))) := by
    intro v y
    unfold decodeNat
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : S j = true
    · set idx : Fin 280 := eT.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      have h1 : mkZ (eSplit (v, y)) j = eSplit (v, y) idx := by simp [mkZ, hj, idx]
      have h2 : mkZ (eSplit (fun _ => false, y)) j = eSplit (fun _ => false, y) idx := by simp [mkZ, hj, idx]
      have h3 : mkZ (eSplit (v, fun _ => false)) j = eSplit (v, fun _ => false) idx := by simp [mkZ, hj, idx]
      rw [h1, h2, h3]
      by_cases hlt : idx.val < 9
      · simp [eSplit, hlt]
      · simp [eSplit, hlt]
    · have hf : S j = false := Bool.eq_false_iff.mpr hj
      rw [hmkZ_false _ j hf, hmkZ_false _ j hf, hmkZ_false _ j hf]; simp
  let gPair : ZMod p521_p → ℝ := fun w => p521ChiR50 w * p521ChiR50 (w + Δ)
  -- Non-dyadic `2m`-th moment (`m = 84`, `2m = 168`) over `Fin 280 → Bool` via the power-mean inequality!
  have hupper_m : ∀ (m : ℕ), 1 ≤ m → 2 * m < p521_p →
      (∑ u : Fin 280 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) ^ (2 * m) ≤
        ((2 : ℝ) ^ 271) ^ (2 * m - 1) *
          ((doubleFact m : ℝ) * (((2 : ℝ) ^ 9) ^ m) * (p521_p : ℝ) +
            (((2 : ℝ) ^ 9) ^ (2 * m)) * (((12 * m : ℕ) : ℝ) * Real.sqrt (p521_p : ℝ))) := by
    intro m hm hm_lt
    have hsplit_sum : (∑ u : Fin 280 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) =
        ∑ v : Fin 271 → Bool, ∑ y : Fin 9 → Bool, gPair ((x₀ + φB v) + φA y) := by
      rw [← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
      dsimp only [φA, φB]
      rw [hsplit_dec v y, Nat.cast_add, add_comm (decodeNat (mkZ (eSplit (fun _ => false, y))) : ZMod p521_p),
        add_assoc]
    rw [hsplit_sum]
    have hcs := pow_even_sum_le_card_pow_mul_sum_pow (Finset.univ : Finset (Fin 271 → Bool))
      (fun v => ∑ y : Fin 9 → Bool, gPair ((x₀ + φB v) + φA y)) m hm
    have hQB_cast : ((Finset.univ : Finset (Fin 271 → Bool)).card : ℝ) = (2 : ℝ) ^ 271 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
    have hQA_cast : (Fintype.card (Fin 9 → Bool) : ℝ) = (2 : ℝ) ^ 9 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [hQB_cast] at hcs
    let Fm : ZMod p521_p → ℝ := fun w => (∑ y : Fin 9 → Bool, gPair (w + φA y)) ^ (2 * m)
    have hFm_nn : ∀ w : ZMod p521_p, 0 ≤ Fm w := fun _ => Even.pow_nonneg (even_two_mul m) _
    have hinj_B : Set.InjOn (fun v : Fin 271 → Bool => x₀ + φB v)
        ((Finset.univ : Finset (Fin 271 → Bool)) : Set (Fin 271 → Bool)) :=
      fun _ _ _ _ hEq => hφB_inj (add_left_cancel hEq)
    have hext_Fp : (∑ v : Fin 271 → Bool, Fm (x₀ + φB v)) ≤ ∑ w : ZMod p521_p, Fm w := by
      rw [← Finset.sum_image hinj_B]
      exact Finset.sum_le_univ_sum_of_nonneg hFm_nn
    have hmom := symbolic_even_moment_fp_le m hm_lt hΔ_ne φA hφA_inj
    rw [hQA_cast] at hmom
    have hcs' : (∑ v : Fin 271 → Bool, ∑ y : Fin 9 → Bool, gPair ((x₀ + φB v) + φA y)) ^ (2 * m) ≤
        ((2 : ℝ) ^ 271) ^ (2 * m - 1) * ∑ v : Fin 271 → Bool, Fm (x₀ + φB v) := by
      simpa only [Fm] using hcs
    exact hcs'.trans (mul_le_mul_of_nonneg_left (hext_Fp.trans hmom) (by positivity))
  have hupper84 : (∑ u : Fin 280 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) ^ (2 * 84) <
      ((2 : ℝ) ^ 280 - 16) ^ (2 * 84) :=
    (hupper_m 84 (by decide) (by unfold p521_p; decide)).trans_lt burgess_margin_280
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
  -- The ONLY `u : Fin 280 → Bool` that can make `decodeNat (...) = 2^521 - 1 = p521_p` is `uTop := fun _ => true`!
  let uTop : Fin 280 → Bool := fun _ => true
  have hlt_of_ne_uTop : ∀ (c : Fin 521 → Bool) (u : Fin 280 → Bool),
      u ≠ uTop → decodeNat (fun j => if S j then mkZ u j else c j) < p521_p := by
    intro c u hne_top
    have hex_f : ∃ i : Fin 280, u i = false := by
      by_contra hall; push Not at hall
      apply hne_top; funext i; exact Bool.eq_true_of_not_eq_false (hall i)
    obtain ⟨i, hi_f⟩ := hex_f
    have hSi : S (eT i).1 = true := (Finset.mem_filter.mp (eT i).2).2
    refine decodeNat_lt_p521_p_of_false_bit _ (j₀ := (eT i).1) ?_
    simp only [hSi, ↓reduceIte, hmkZ_eT u i, hi_f]
  have hgood : ∀ u : Fin 280 → Bool, u ≠ uTop → gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p)) = 1 := by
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
    dsimp only [gPair, p521ChiR50]
    rw [quadraticChar_apply, quadraticChar_apply]
    unfold quadraticCharFun
    rw [ite_eq_right_iff.mpr (fun h => absurd h (p521CubicPoly_eval_ne_zero _)),
        ite_eq_right_iff.mpr (fun h => absurd h (p521CubicPoly_eval_ne_zero _))]
    split_ifs with h1 h2 h3
    · norm_num
    · exact absurd (hiff_sq.mpr h1) h2
    · exact absurd (hiff_sq.mp h3) h1
    · norm_num
  have hlower : (2 : ℝ) ^ 280 - 16 ≤ ∑ u : Fin 280 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uTop)]
    have hrest_eq : (∑ u ∈ Finset.univ.erase uTop, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) =
        (2 : ℝ) ^ 280 - 1 := by
      have hcongr : (∑ u ∈ Finset.univ.erase uTop, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) =
          ∑ _u ∈ Finset.univ.erase uTop, (1 : ℝ) :=
        Finset.sum_congr rfl fun u hu => hgood u (Finset.mem_erase.mp hu).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ uTop), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hpos : 1 ≤ 2 ^ 280 := Nat.one_le_two_pow
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hrest_eq]
    have hsq_top : (gPair (x₀ + (decodeNat (mkZ uTop) : ZMod p521_p))) ^ 2 = 1 := by
      change (p521ChiR50 _ * p521ChiR50 _) ^ 2 = 1
      rw [mul_pow, sq, sq, p521ChiR50_mul_self, p521ChiR50_mul_self, mul_one]
    exact sub_16_le_add_sub_one_46 (sq_eq_one_ge_neg_one_46 hsq_top)
  have hnn_lhs : (0 : ℝ) ≤ (2 : ℝ) ^ 280 - 16 := by
    refine sub_nonneg.mpr ?_
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ 280 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow_ge : ((2 : ℝ) ^ 280 - 16) ^ (2 * 84) ≤
      (∑ u : Fin 280 → Bool, gPair (x₀ + (decodeNat (mkZ u) : ZMod p521_p))) ^ (2 * 84) :=
    pow_le_pow_left₀ hnn_lhs hlower (2 * 84)
  exact not_lt_of_ge hpow_ge hupper84


/-! ### 1.5 `HasStrongSubcubeSep` Down to Dimension `282`, `HasAllQ23DownTo40 282`,
`IsKMixed521 241`, & Full-`B₂` `760 ≤ C.size` -/

private noncomputable def subcubeRestrict521_50 {m : ℕ} (f : (Fin 521 → Bool) → Bool)
    (emb : Fin m ↪ Fin 521) (bg : Fin 521 → Bool) (y : Fin m → Bool) : Bool :=
  f (fun j => if h : ∃ i : Fin m, emb i = j then y (Classical.choose h) else bg j)

private lemma subcubeRestrict521_50_restrictFn {m : ℕ} (f : (Fin 521 → Bool) → Bool)
    (emb : Fin (m + 1) ↪ Fin 521) (bg : Fin 521 → Bool) (i : Fin (m + 1)) (c : Bool) :
    restrictFn (subcubeRestrict521_50 f emb bg) i c =
      subcubeRestrict521_50 f ((Fin.succAboveEmb i).trans emb)
        (Function.update bg (emb i) c) := by
  classical
  funext y
  unfold restrictFn subcubeRestrict521_50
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

private lemma subcubeRestrict521_50_strongSep {m : ℕ} (hm : 282 ≤ m)
    (emb : Fin m ↪ Fin 521) (bg : Fin 521 → Bool) :
    HasStrongSubcubeSep (subcubeRestrict521_50 isValidP521XBool521 emb bg) := by
  classical
  intro i j hij p q hpq
  let avail : Finset (Fin m) := (Finset.univ.erase i).erase j
  have havail_card : 280 ≤ avail.card := by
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
  have hF521_card : F521.card = 280 := by
    rw [Finset.card_image_of_injective _ emb.injective, hFcard]
  let S : Fin 521 → Bool := fun k => decide (k ∈ F521)
  have hS_card : (Finset.univ.filter fun k : Fin 521 => S k = true).card = 280 := by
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
  obtain ⟨z, _, hneq⟩ := p521_isValidP521XBool521_subcube_shift_ne_280 S hS_card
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
  unfold subcubeRestrict521_50
  rw [← hval_eq p z, ← hval_eq q z]
  exact hneq

private lemma subcubeRestrict521_50_hasAllQ23DownTo_282 :
    ∀ (d : ℕ) (emb : Fin (282 + d) ↪ Fin 521) (bg : Fin 521 → Bool),
      HasAllQ23DownTo40 282 (subcubeRestrict521_50 isValidP521XBool521 emb bg)
  | 0, emb, bg =>
      HasAllQ23DownTo40.base (subcubeRestrict521_50_strongSep le_rfl emb bg).toHasQ23
  | d + 1, emb, bg => by
      refine HasAllQ23DownTo40.step (Nat.le_add_right 282 d)
        (subcubeRestrict521_50_strongSep (by show 282 ≤ 282 + (d + 1); omega) emb bg).toHasQ23
        (fun i c => ?_)
      rw [subcubeRestrict521_50_restrictFn]
      exact subcubeRestrict521_50_hasAllQ23DownTo_282 d ((Fin.succAboveEmb i).trans emb)
        (Function.update bg (emb i) c)

/-- **HEADLINE 50A — `239`-Level `HasAllQ23DownTo40 282` on Literal `NIST P-521`
(`+3` Levels Past Shield 46's `285` / `236` Levels):** -/
theorem p521_isValidP521X_hasAllQ23DownTo_282 :
    HasAllQ23DownTo40 282 isValidP521XBool521 := by
  have h0 := subcubeRestrict521_50_hasAllQ23DownTo_282 239 (Function.Embedding.refl (Fin 521))
    (fun _ => false)
  have hid : subcubeRestrict521_50 isValidP521XBool521 (Function.Embedding.refl (Fin 521))
      (fun _ => false) = isValidP521XBool521 := by
    funext x; unfold subcubeRestrict521_50; congr 1; funext j
    have hex : ∃ i : Fin 521, (Function.Embedding.refl (Fin 521)) i = j := ⟨j, rfl⟩
    have hch : Classical.choose hex = j := Classical.choose_spec hex
    simp only [hex, ↓reduceDIte, hch]
  rwa [hid] at h0

/-- **HEADLINE 50B — `241`-Mixed Subfunction Distinctness (`IsKMixed521 241`, `2^{241}` Pairwise
Distinct Subfunctions) on Literal `NIST P-521` (`+3` Past Shield 46's `238`-Mixed):** -/
theorem p521_isValidP521X_isKMixed_241 :
    IsKMixed521 241 isValidP521XBool521 := by
  intro T hT c₁ c₂ hc₁ hc₂ hne
  have hT_true : (Finset.univ.filter fun j : Fin 521 => T j = true).card = 280 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 521)))
      (p := fun j : Fin 521 => T j = false)
    have hnot : (Finset.univ.filter fun j : Fin 521 => ¬ T j = false) =
        Finset.univ.filter (fun j : Fin 521 => T j = true) := by
      ext j; simp

    rw [hnot, Finset.card_univ, Fintype.card_fin, hT] at hsum
    omega
  exact p521_isValidP521XBool521_subcube_shift_ne_280 T hT_true c₁ c₂ hc₁ hc₂ hne


/-- **HEADLINE 50C — Full 16-Gate `B₂` on Literal `NIST P-521` Curve Membership
(`760 ≤ C.size`, `1,998 ≤ b2CircuitWeighted32_40 C`, `2,997 ≤ C.weightedSize`; `+3` gates past
Shield 46's `757` / `1,986` / `2,979`):** Schnorr-rate `2n - r` with `r = 282`, plus the `(3,2;6)`
and `(5,3;9)` weighted engines, all driven by `HasAllQ23DownTo40 282`. -/
theorem p521_isValidP521X_b2_size_ge_760 (b : Bool) (C : B2Circuit 521 1)
    (hcomp : ∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) :
    760 ≤ C.size ∧ 1998 ≤ b2CircuitWeighted32_40 C ∧ 2997 ≤ C.weightedSize := by
  have hsz := b2_size_ge_two_mul_sub_of_hasAllQ23DownTo40 (r := 282) (by decide)
    p521_isValidP521X_hasAllQ23DownTo_282 b C hcomp
  have hwt32 := b2_weighted32_ge_of_hasAllQ23DownTo40 (r := 282) (by decide)
    p521_isValidP521X_hasAllQ23DownTo_282 b C hcomp
  have hwt53 := b2_weighted53_ge_of_hasAllQ23DownTo40 (r := 282) (by decide)
    p521_isValidP521X_hasAllQ23DownTo_282 b C hcomp
  exact ⟨by omega, by omega, by omega⟩


end Section1BurgessWeil280

/-! ============================================================================
## Section 2: Pure-Constant `3.5`-Gates/Step All-AND (`U₂`) Gate-Elimination Engine Re-Based at
Dimension `282` (`1,120 ≤ binaryGateCount C` & `1,129 ≤ C.size` on `isValidP521XBool521`)
& Razborov–Rudich Non-Naturality at `s = 1,119`

The engine is Shield 46's (`N1`–`N3` normalization, bipartite double counting, Case `B3D`
7-for-2 fallback), re-derived here because every engine lemma is `private` in Shield 46 and its
base dimension `285` is hard-wired; the ONLY mathematical change is that the three extra
Burgess–Weil levels (`282`, `283`, `284`) now feed the induction (base `280 + 3 = 283 ≤ s`).
============================================================================ -/

section Section2U2Beyond2n50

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

/-! ### 2.1–2.5 Shared `3.5`-Gates/Step All-AND `U₂` Engine at `baseDim = 282 + 0 = 282`

Subsections 2.1–2.5 (`B2Op` algebra, subcube separation, `N1`–`N3` normalization, bipartite
double-counting, and the `3.5`-gates/step all-AND induction) are no longer duplicated here: they
live once, parameterized by the base-dimension offset `dOff`, in
`RhoFloor/P521SingleOutputU2Engine.lean`.

Shield 50 instantiates `dOff = 0`, i.e. base dimension `282 + 0 = 282`, recovering the re-based
`7 * (U.card - 282) + 566 ≤ 2 * C.size` core bound verbatim. -/

export RhoFloor.P521SingleOutputU2Engine
  (andType_not_linear_46 OnSubcube521)

/-- Shield 50's instantiation of the engine's sole Section 1 input: the dimension-`280`
(`= 280 + 0`) shifted non-collision separation proved as
`p521_isValidP521XBool521_subcube_shift_ne_280`. -/
instance instHasP521SubcubeShift50 :
    RhoFloor.P521SingleOutputU2Engine.HasP521SubcubeShift 0 where
  shift_ne := by
    intro S hcard c₁ c₂ hc₁ hc₂ hne
    exact p521_isValidP521XBool521_subcube_shift_ne_280 S (by omega) c₁ c₂ hc₁ hc₂ hne

/-- On ANY subcube `(U, bg)` of dimension `281 ≤ U.card`, EVERY active coordinate `i ∈ U` is
essential for `isValidP521XBool521`! -/
private lemma p521_subcube_coord_essential {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 281 ≤ U.card) {i : Fin 521} (hi : i ∈ U) :
    ∃ z : Fin 521 → Bool, OnSubcube521 U bg z ∧
      isValidP521XBool521 (Function.update z i false) ≠
      isValidP521XBool521 (Function.update z i true) :=
  RhoFloor.P521SingleOutputU2Engine.p521_subcube_coord_essential (dOff := 0) (by omega) hi

/-- **Core `3.5`-Gates/Step All-AND Subcube Gate-Elimination Theorem (`7 * (U.card - 282) + 566 ≤ 2 * C.size`):**
For EVERY subcube `(U, bg)` of dimension `282 ≤ U.card` and EVERY zero-linear `C : B2Circuit 521 1`
computing `xor b isValidP521XBool521` on `(U, bg)`, `7 * (U.card - 282) + 566 ≤ 2 * C.size`! -/
theorem p521_subcube_allAnd_two_mul_size_ge_282 :
    ∀ (s : ℕ) (U : Finset (Fin 521)) (bg : Fin 521 → Bool) (b : Bool) (C : B2Circuit 521 1),
      C.size = s →
      282 ≤ U.card →
      C.linearGateCount = 0 →
      (∀ z : Fin 521 → Bool, OnSubcube521 U bg z →
        C.eval z 0 = xor b (isValidP521XBool521 z)) →
      7 * (U.card - 282) + 566 ≤ 2 * C.size := by
  intro s U bg b C hsz hU hlin hcomp
  have h := RhoFloor.P521SingleOutputU2Engine.p521_subcube_allAnd_two_mul_size_ge
    (dOff := 0) s U bg b C hsz (by omega) hlin hcomp
  omega

/-! ### 2.6 Headline `U₂` Breakthrough Past `2n = 1,042` (`1,120 ≤ binaryGateCount C` & `1,129 ≤ C.size`)
& Sharp Razborov–Rudich Non-Naturality at `s = 1,119` -/

/-- **Zero-Linear `B₂` Breakthrough Past `2n = 1,042` (`1,120 ≤ C.size`):**
Every zero-linear `B2Circuit 521 1` computing `xor b isValidP521XBool521` has `1,120 ≤ C.size`
(`+321` gates past Shield 43's `799`, `+8` past Shield 46's `1,112`, and `+78` past `2n = 1,042`). -/
theorem p521_isValidP521X_b2_noLinear_size_ge_1120 (b : Bool) (C : B2Circuit 521 1)
    (hlin : C.linearGateCount = 0)
    (hcomp : ∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) :
    1120 ≤ C.size := by
  have hcard : (Finset.univ : Finset (Fin 521)).card = 521 := by simp
  have h2 := p521_subcube_allAnd_two_mul_size_ge_282 C.size Finset.univ (fun _ => false) b C rfl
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
`x ↦ isValidP521XBool521 (fun i => xor (mask i) (x i))` requires `≥ 1,120` binary gates in ANY
raw `Cslib` De Morgan `BoolCircuit 521 1`! -/
theorem p521_xorShifted_u2_binaryGateCount_ge_1120 (mask : Fin 521 → Bool) (C : BoolCircuit 521 1)
    (hcomp : ∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 (fun i => xor (mask i) (x i))) :
    1120 ≤ binaryGateCount C := by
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
      have hU : 281 ≤ (Finset.univ : Finset (Fin 521)).card := by simp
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
      have h1120 := p521_isValidP521X_b2_noLinear_size_ge_1120 neg C_b2 hCb2_lin hCb2_comp
      change 1120 ≤ S.size at h1120
      omega

/-- **HEADLINE 50D — Raw `Cslib` `U₂` Binary-Gate Breakthrough Past `2n = 1,042` on Literal
`NIST P-521` Curve Membership (`1,120 ≤ binaryGateCount C`, `+321` Past Shield 43's `799`, `+8` Past Shield 46's `1,112`):** -/
theorem p521_isValidP521X_u2_binaryGateCount_ge_1120 (C : BoolCircuit 521 1)
    (hcomp : ∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 x) :
    1120 ≤ binaryGateCount C :=
  p521_xorShifted_u2_binaryGateCount_ge_1120 (fun _ => false) C (fun x => by simpa using hcomp x)

/-- **HEADLINE 50E — Raw `Cslib` `U₂` Total-Size Breakthrough Past `2n = 1,042` on Literal
`NIST P-521` Curve Membership (`1,129 ≤ C.size`, `+321` Past Shield 43's `808`, `+8` Past Shield 46's `1,121`):**
Stacks `1,120 ≤ binaryGateCount C` with Shield 32's sharp Markov floor `9 ≤ notGateCount C`! -/
theorem p521_isValidP521X_u2_size_ge_1129 (C : BoolCircuit 521 1)
    (hcomp : ∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 x) :
    1129 ≤ C.size := by
  have hbin := p521_isValidP521X_u2_binaryGateCount_ge_1120 C hcomp
  have hnot := (p521_isValidP521X_circuit_depth_and_size_floor C hcomp).2.2.2.1
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

theorem xorShiftedP521XFamily_isUseful_1119 :
    NaturalProofs.IsUseful IsXorShiftedP521XPred521 1119 := by
  rintro f ⟨C, hCsize, hCcomp⟩ ⟨mask, rfl⟩
  have h1120 : 1120 ≤ binaryGateCount C :=
    p521_xorShifted_u2_binaryGateCount_ge_1120 mask C (fun x => hCcomp x)
  have hle : binaryGateCount C ≤ C.size := binaryGateCount_le_size C
  omega

theorem xorShiftedP521XFamily_not_natural_1119 (t : ℕ) :
    ¬ NaturalProofs.IsNaturalProperty IsXorShiftedP521XPred521 1 (2 ^ 521) t 1119 :=
  fun hnat => xorShiftedP521XFamily_not_isLarge_two_pow_521 hnat.1

end Section2U2Beyond2n50


/-! ============================================================================
## Section 3: Master Shield 50 Suite
============================================================================ -/

section Section3MasterSuite

set_option exponentiation.threshold 522

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521GateElimBeyond782Floor
open RhoFloor.P521GateWallBreakthrough

/-- **Shield 50 Master Suite on Literal `NIST P-521` (`p521_p = 2^521 - 1`):** every single-output
`isValidP521XBool521` (`521 → 1`) record of this module, each strictly past Shield 46:
1. **Burgess–Weil subcube non-collision at `k = 280`** (Shield 46: `283`): every `280`-bit subcube
   separates every pair of distinct backgrounds.
2. **`HasAllQ23DownTo40 282`** (`239` levels; Shield 46: `285` / `236`) and **`IsKMixed521 241`**
   (Shield 46: `238`).
3. **Full 16-gate `B₂`:** `760 ≤ C.size`, `1,998 ≤ b2CircuitWeighted32_40 C`,
   `2,997 ≤ C.weightedSize` (Shield 46: `757` / `1,986` / `2,979`).
4. **Zero-linear `B₂`:** `1,120 ≤ C.size` (Shield 46: `1,112`).
5. **Raw `Cslib` `U₂`:** `1,120 ≤ binaryGateCount C` and `1,129 ≤ C.size` (Shield 46: `1,112` /
   `1,121`; `2n = 1,042` exceeded by `78` / `87`).
6. **Razborov–Rudich non-naturality** of the XOR-shifted family at `s = 1,119` (Shield 46: `1,111`). -/
def P521Shield50Suite : Prop :=
  -- 1. k = 280 Burgess–Weil subcube non-collision
  (∀ (S : Fin 521 → Bool),
    (Finset.univ.filter fun j : Fin 521 => S j = true).card = 280 →
    ∀ (c₁ c₂ : Fin 521 → Bool),
      (∀ j, S j = true → c₁ j = false) → (∀ j, S j = true → c₂ j = false) → c₁ ≠ c₂ →
      ∃ z : Fin 521 → Bool, (∀ j, S j = false → z j = false) ∧
        isValidP521XBool521 (fun j => if S j then z j else c₁ j) ≠
        isValidP521XBool521 (fun j => if S j then z j else c₂ j)) ∧
  -- 2. 239-level Q_{2,3} & 241-mixedness
  HasAllQ23DownTo40 282 isValidP521XBool521 ∧
  IsKMixed521 241 isValidP521XBool521 ∧
  -- 3. Full 16-gate B₂
  (∀ (b : Bool) (C : B2Circuit 521 1),
    (∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) →
    760 ≤ C.size ∧ 1998 ≤ b2CircuitWeighted32_40 C ∧ 2997 ≤ C.weightedSize) ∧
  -- 4. Zero-linear B₂
  (∀ (b : Bool) (C : B2Circuit 521 1),
    C.linearGateCount = 0 →
    (∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) →
    1120 ≤ C.size) ∧
  -- 5. Raw Cslib U₂
  (∀ C : BoolCircuit 521 1,
    (∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 x) →
    1120 ≤ binaryGateCount C ∧ 1129 ≤ C.size) ∧
  -- 6. Razborov–Rudich non-naturality at s = 1,119
  (IsXorShiftedP521XPred521 isValidP521XBool521 ∧
   NaturalProofs.IsUseful IsXorShiftedP521XPred521 1119 ∧
   (∀ t : ℕ, ¬ NaturalProofs.IsNaturalProperty IsXorShiftedP521XPred521 1 (2 ^ 521) t 1119))

/-- **Master Theorem (`p521_shield50_suite`):** unconditional proof of `P521Shield50Suite`. -/
theorem p521_shield50_suite : P521Shield50Suite :=
  ⟨p521_isValidP521XBool521_subcube_shift_ne_280,
   p521_isValidP521X_hasAllQ23DownTo_282,
   p521_isValidP521X_isKMixed_241,
   p521_isValidP521X_b2_size_ge_760,
   p521_isValidP521X_b2_noLinear_size_ge_1120,
   fun C hC => ⟨p521_isValidP521X_u2_binaryGateCount_ge_1120 C hC,
                p521_isValidP521X_u2_size_ge_1129 C hC⟩,
   ⟨isValidP521XBool521_mem_xorShiftedFamily,
    xorShiftedP521XFamily_isUseful_1119,
    xorShiftedP521XFamily_not_natural_1119⟩⟩

end Section3MasterSuite

end RhoFloor.P521FableFrontierBreakthrough

