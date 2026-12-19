module

public import RhoFloor.P521SingleOutputBeyond2nFloor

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

/-- On ANY subcube `(U, bg)` of dimension `281 ≤ U.card`, EVERY active coordinate `i ∈ U` is
essential for `isValidP521XBool521`! -/
private lemma p521_subcube_coord_essential {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 281 ≤ U.card) {i : Fin 521} (hi : i ∈ U) :
    ∃ z : Fin 521 → Bool, OnSubcube521 U bg z ∧
      isValidP521XBool521 (Function.update z i false) ≠
      isValidP521XBool521 (Function.update z i true) := by
  have her_card : 280 ≤ (U.erase i).card := by
    rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq her_card
  have hi_not_T : i ∉ T := fun hm => (Finset.mem_erase.mp (hT_sub hm)).1 rfl
  let S : Fin 521 → Bool := fun j => decide (j ∈ T)
  have hS_card : (Finset.univ.filter fun j : Fin 521 => S j = true).card = 280 := by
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
    p521_isValidP521XBool521_subcube_shift_ne_280 S hS_card c₁ c₂ hc₁ hc₂ hne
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

/-- On ANY subcube `(U, bg)` of dimension `282 ≤ U.card`, EVERY pair `x ≠ y ∈ U` and EVERY pair of
distinct 2-bit assignments `p ≠ q` are separated by `isValidP521XBool521`! -/
private lemma p521_subcube_strongSep {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 282 ≤ U.card) {x y : Fin 521} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (p q : Bool × Bool) (hpq : p ≠ q) :
    ∃ z : Fin 521 → Bool, OnSubcube521 U bg z ∧
      isValidP521XBool521 (Function.update (Function.update z x p.1) y p.2) ≠
      isValidP521XBool521 (Function.update (Function.update z x q.1) y q.2) := by
  have hy_er : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have her_card : 280 ≤ ((U.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hx]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq her_card
  have hx_not_T : x ∉ T := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT_sub hm))).1 rfl
  have hy_not_T : y ∉ T := fun hm => (Finset.mem_erase.mp (hT_sub hm)).1 rfl
  let S : Fin 521 → Bool := fun j => decide (j ∈ T)
  have hS_card : (Finset.univ.filter fun j : Fin 521 => S j = true).card = 280 := by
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
    p521_isValidP521XBool521_subcube_shift_ne_280 S hS_card c₁ c₂ hc₁ hc₂ hne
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

/-- On ANY subcube `(U, bg)` of dimension `281 ≤ U.card`, `isValidP521XBool521` is non-constant,
every `i ∈ U` lies in `C.program.wireSupport (C.outputs 0)`, `U.card ≤ C.size + 1`, and
`C.outputs 0` cannot be an input wire! -/
private lemma p521_subcube_base_size_and_output {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 281 ≤ U.card) (b : Bool) (C : B2Circuit 521 1)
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

/-! ### 2.5 The `3.5`-Gates/Step All-AND Induction Engine Re-Based Down to Dimension `282` -/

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

/-- 1-variable subcube reduction wrapper on `{z | OnSubcube521 U bg z ∧ z x = a}` (`282 ≤ U.card`). -/
private lemma b2_step_one_var_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 282 ≤ U.card) {x : Fin 521} (hxU : x ∈ U) (a b : Bool)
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
  have hU_er : 281 ≤ (U.erase x).card := by rw [Finset.card_erase_of_mem hxU]; omega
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

/-- 2-variable subcube reduction wrapper on `{z | OnSubcube521 U bg z ∧ z x = a ∧ z y = ay}` (`283 ≤ U.card`). -/
private lemma b2_step_two_var_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 283 ≤ U.card) {x y : Fin 521} (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y)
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
  have hU_er2 : 281 ≤ ((U.erase x).erase y).card := by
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

/-- On any subcube of dimension `282 ≤ U.card`, BOTH inputs `x, y ∈ U` of an `AND`-type input gate `g₀`
MUST have another reader `g₁ ≠ g₀` and `g₂ ≠ g₀`! -/
private lemma b2_input_gate_both_fanout_ge_two_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 282 ≤ U.card) (b : Bool) (C : B2Circuit 521 1)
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
    have hU_er : 281 ≤ (U.erase y).card := by rw [Finset.card_erase_of_mem hyU]; omega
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
    have hU_er : 281 ≤ (U.erase x).card := by rw [Finset.card_erase_of_mem hxU]; omega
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

/-- Same-pair contradiction (`B2`): if `g₀` and `g₁` are the ONLY readers of `x` and `y` (`282 ≤ U.card`),
then `(op₀, op₁)` CANNOT agree on `(false, false) = (true, true)` or `(false, true) = (true, false)`! -/
private lemma b2_same_pair_no_diag_inv_46 {U : Finset (Fin 521)} {bg : Fin 521 → Bool}
    (hU : 282 ≤ U.card) (b : Bool) (C : B2Circuit 521 1)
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
          7 * (U.card - 282) + 566 ≤ 2 * s from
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
                -- **Base Case `U.card = 282` (`3` gates `{g₀, g₁_ex, h_ex}` eliminated → `280 + 3 = 283 ≤ s`):**
                by_cases hU282 : U.card = 282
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
                  have hU_er_card : (U.erase x).card = 281 := by
                    rw [Finset.card_erase_of_mem hxU]; omega
                  have h280 : 280 ≤ C'.size := by
                    have hb281 := (p521_subcube_base_size_and_output (by omega) b' C' hcomp').2.1
                    omega
                  omega
                -- **Inductive Step `283 ≤ U.card`:**
                have hU283 : 283 ≤ U.card := by omega
                -- Uniform 1-variable `≥ 4`-elimination win helper:
                have hwin_1var : ∀ (z_in : Fin 521) (_ : z_in ∈ U) (val : Bool)
                    (Q : B2Program 521 C.size),
                    Q.linearGateCount = 0 →
                    (∀ z : Fin 521 → Bool, OnSubcube521 U bg z → z z_in = val →
                      Q.trace z (C.outputs 0) = xor b (isValidP521XBool521 z)) →
                    4 ≤ (b2SimplifyProgram (b2FixOneInMap46 z_in val) Q).eliminated.card →
                    7 * (U.card - 282) + 566 ≤ 2 * s := by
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
                  b2_step_two_var_46 hU283 hxU hyU hxy (!cL₀) (!cR₀) b C hlin hcomp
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
                    7 * (U.card - 282) + 566 ≤ 2 * s := by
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
                    7 * (U.card - 282) + 566 ≤ 2 * s := by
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
                by_cases hU283_eq : U.card = 283
                · have h280 : 280 ≤ C2'.size := by
                    have hb281 := (p521_subcube_base_size_and_output (by omega) b2' C2' hC2'comp).2.1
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
              change 7 * (U.card - 282) + 566 ≤ 2 * k at hih; omega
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
                change 7 * (U.card - 282) + 566 ≤ 2 * SN.size at hih; omega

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

