module

public import RazborovSmolenskyAC0p.BooleanLowerBounds

@[expose] public section

namespace RazborovSmolenskyAC0p

open scoped BigOperators

/-! ## Section 7: Pullbacks to `Mul_n`, `IntAdd_n`, `PopCount_n`, and `IntMul_N`

This section connects the pure-kernel Razborov–Smolensky exponential bounds directly to
`RhoFloor`'s arithmetic and multiplication benchmark suite, certifying the COMPLETE
constant-depth arithmetic classification:
- **7A (`Mul_n` — carryless `𝔽₂` polynomial multiplication):**
  - `Mul_n ∉ AC⁰[p]` for EVERY odd prime `p` (exponential lower bound `p ^ ℓ ≤ 8 * C.size`
    via middle bit `n - 1` at `y = all-1s`), while
  - `Mul_n ∈ AC⁰[2]` (explicit depth-`2`, linear-size `≤ n + 1` `AC0pCircuit 2 (n + n)` per bit).
- **7B (`IntAdd_n` — 2-operand binary integer addition):**
  - `IntAdd_n ∈ AC⁰` (honest carry-lookahead upper bound: explicit `MOD_q`-free `AC0Circuit`
    of constant depth `≤ 5` and quadratic size `≤ 16 * (n + 1) ^ 2` for every bit `k ≤ n`).
- **7C (`PopCount_n` — iterated addition / Hamming weight):**
  - `PopCount_n ∉ AC⁰[p]` for every odd prime `p` (via LSB bit `0` = `Parity_n`), AND
  - `PopCount_n ∉ AC⁰[2]` (via MSB bit `t - 1` at `m = 2 ^ t - 1` = `MAJ_m`).
- **7D (`IntMul_N` — binary integer multiplication):**
  - Spaced-block zero-carry gadget `A(x) = ∑ x_i 2^{i t}`, `B = ∑ 2^{j t}` extracts
    `PopCount_m(x)` into block `m - 1`, giving:
    - `IntMul_N ∉ AC⁰[p]` for every odd prime `p` (bit `(m - 1) * t` = `Parity_m`), AND
    - `IntMul_N ∉ AC⁰[2]` (bit `m * t - 1` = `MAJ_m` at `m = 2 ^ t - 1`, breaking `AC⁰[2]`
      EVEN WITH unbounded fan-in `XOR` gates!).
-/

/-! ### 7A. Carryless `𝔽₂` Polynomial Multiplication `Mul_n` -/

/-- Output bit `k` of carryless `𝔽₂` polynomial multiplication `(∑ x_i t^i)(∑ y_j t^j)`. -/
def polyMulBit (n k : ℕ) (x y : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.val + p.2.val = k ∧ x p.1 = true ∧ y p.2 = true)).card % 2 ≠ 0)

/-- Flat `2n`-input version of `polyMulBit n k` matching `AC0pCircuit q (n + n)`. -/
def mulFnBit (n k : ℕ) (z : Fin (n + n) → Bool) : Bool :=
  polyMulBit n k (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd n j))

/-- Middle bit `n - 1` of `Mul_n` at `y = all-1s` equals `Parity_n(x)`. -/
theorem polyMulBit_middle_all_ones {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    polyMulBit n (n - 1) x (fun _ => true) = parityFn n x := by
  have hcard :
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1.val + p.2.val = n - 1 ∧ x p.1 = true ∧ (true : Bool) = true)).card =
      hammingWeight x := by
    rw [hammingWeight]
    symm
    refine Finset.card_bij (fun i _ => (i, ⟨n - 1 - i.val, by omega⟩)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨by omega, hi, trivial⟩
    · intro i₁ _ i₂ _ h
      exact (Prod.mk.inj h).1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.1, by simp [hp.2.1], ?_⟩
      ext
      · rfl
      · simp; omega
  simp only [polyMulBit, parityFn, modqFn]
  exact congrArg (fun k => decide (k % 2 ≠ 0)) hcard

/-- Restriction fixing the second operand `y` of `Mul_n` to `all-1s` while leaving `x` free. -/
def mulMiddleRestrict (n : ℕ) : Fin (n + n) → Fin n ⊕ Bool :=
  fun idx => if h : idx.val < n then Sum.inl ⟨idx.val, h⟩ else Sum.inr true

theorem mulFnBit_applyRestrict_middle {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    mulFnBit n (n - 1) (AC0pCircuit.applyRestrict (mulMiddleRestrict n) x) = parityFn n x := by
  have h1 : (fun i : Fin n =>
      AC0pCircuit.applyRestrict (mulMiddleRestrict n) x ⟨i.val, by omega⟩) = x := by
    funext i
    simp [AC0pCircuit.applyRestrict, mulMiddleRestrict, i.isLt]
  have h2 : (fun j : Fin n =>
      AC0pCircuit.applyRestrict (mulMiddleRestrict n) x ⟨n + j.val, by omega⟩) =
      (fun _ => true) := by
    funext j
    have hge : ¬ (n + j.val < n) := by omega
    simp [AC0pCircuit.applyRestrict, mulMiddleRestrict, hge]
  simp only [mulFnBit, Fin.castAdd, Fin.castLE, Fin.natAdd, h1, h2]
  exact polyMulBit_middle_all_ones hn x

/-- **FLAGSHIP PULLBACK C1 (`Mul_n ∉ AC⁰[p]` — Quantitative Exponential Bound):**
For every odd prime `p`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit p (n + n)` computing the
middle bit `n - 1` of carryless `𝔽₂` polynomial multiplication `Mul_n`:
whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n`, we have **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_mul_middle_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p (n + n))
    (hcomp : ∀ z : Fin (n + n) → Bool, C.eval z = mulFnBit n (n - 1) z)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by
  let C' := C.restrict (mulMiddleRestrict n)
  have hcomp' : ∀ x : Fin n → Bool, C'.eval x = parityFn n x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, mulFnBit_applyRestrict_middle hn x]
  have hdepth' : C'.depth ≤ C.depth := AC0pCircuit.depth_restrict_le _ C
  have hsize' : C'.size ≤ C.size := AC0pCircuit.size_restrict_le _ C
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase_pos : 1 ≤ (p - 1) * ℓ := Nat.mul_pos (by omega) hℓ
  have hcond' : 16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2 ≤ n := by
    calc
      16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2
          ≤ 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase_pos hdepth') 2)
      _ ≤ n := hcond
  exact (ac0p_parity_exponential_lower_bound p ℓ hp hℓ hn C' hcomp' hcond').trans
    (Nat.mul_le_mul_left 8 hsize')

/-- **`Mul_n ∉ AC⁰[p]` (Complexity-Class Separation for Every Odd Prime `p`):**
For every odd prime `p`, constant depth `d`, and polynomial degree `k`, there exists `N₀` such
that for ALL `n ≥ N₀`, every depth-`≤ d` `AC0pCircuit p (n + n)` computing bit `n - 1` of
`Mul_n` has size `> n ^ k`. -/
theorem mul_n_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p (n + n), C.depth ≤ d →
      (∀ z : Fin (n + n) → Bool, C.eval z = mulFnBit n (n - 1) z) → n ^ k < C.size := by
  rcases parity_not_in_ac0p p hp d k with ⟨N₀, hN₀⟩
  refine ⟨max 1 N₀, fun n hn C hdepth hcomp => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  let C' := C.restrict (mulMiddleRestrict n)
  have hlt : n ^ k < C'.size := hN₀ n hn0 C'
    ((AC0pCircuit.depth_restrict_le _ C).trans hdepth)
    (fun x => by rw [AC0pCircuit.eval_restrict, hcomp, mulFnBit_applyRestrict_middle hn1 x])
  exact lt_of_lt_of_le hlt (AC0pCircuit.size_restrict_le _ C)

/-- Exact helper for counting `true` outputs after `filterMap` + `map`. -/
private theorem count_true_map_filterMap {α β : Type*} (l : List α) (f : α → Option β)
    (g : β → Bool) :
    ((l.filterMap f).map g).count true =
      (l.filter (fun a => match f a with | some b => g b | none => false)).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases hf : f a with
    | none =>
      simp only [List.filterMap_cons, hf, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | some b =>
      simp only [List.filterMap_cons, hf, List.map_cons, List.filter_cons]
      cases hg : g b with
      | false =>
        simp [ih]
      | true =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- Term generator for the explicit depth-2 `AC⁰[2]` circuit computing `mulFnBit n k`. -/
def mulBitAC02Term (n k : ℕ) (i : Fin n) : Option (AC0pCircuit 2 (n + n)) :=
  if h : i.val ≤ k ∧ k - i.val < n then
    some (AC0pCircuit.and [AC0pCircuit.var (Fin.castAdd n i),
      AC0pCircuit.var (Fin.natAdd n ⟨k - i.val, h.2⟩)])
  else
    none

/-- Explicit depth-`≤ 2`, size-`≤ n + 1` `AC⁰[2]` circuit computing bit `k` of `Mul_n`
(`MOD_2` of `AND`s), witnessing the sharp contrast `Mul_n ∈ AC⁰[2]` vs `Mul_n ∉ AC⁰[p]` (`p ≠ 2`). -/
def mulBitAC02Circuit (n k : ℕ) : AC0pCircuit 2 (n + n) :=
  AC0pCircuit.modq ((List.finRange n).filterMap (mulBitAC02Term n k))

/-- **SHARP CONTRAST (`Mul_n ∈ AC⁰[2]`):**
Every output bit `k` of `Mul_n` is computed EXACTLY by `mulBitAC02Circuit n k` in depth `≤ 2`
and linear size `≤ n + 1`. -/
theorem mul_n_in_ac0_2 (n k : ℕ) :
    (∀ z : Fin (n + n) → Bool, (mulBitAC02Circuit n k).eval z = mulFnBit n k z) ∧
    (mulBitAC02Circuit n k).depth ≤ 2 ∧
    (mulBitAC02Circuit n k).size ≤ n + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp only [mulBitAC02Circuit, AC0pCircuit.eval_modq, modqBool, mulFnBit, polyMulBit, Fin.castAdd, Fin.castLE, Fin.natAdd]
    congr 1
    rw [count_true_map_filterMap]
    have hnodup : ((List.finRange n).filter (fun a =>
        match mulBitAC02Term n k a with | some b => b.eval z | none => false)).Nodup :=
      (List.nodup_finRange n).filter _
    have hlen_card : ((List.finRange n).filter (fun a =>
        match mulBitAC02Term n k a with | some b => b.eval z | none => false)).length =
        (Finset.univ.filter (fun i : Fin n =>
          ∃ h : i.val ≤ k ∧ k - i.val < n,
            z ⟨i.val, by omega⟩ = true ∧ z ⟨n + (k - i.val), by omega⟩ = true)).card := by
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_filter, Finset.mem_univ]
      unfold mulBitAC02Term
      split_ifs with h
      · simp only [AC0pCircuit.eval_and, List.all_cons, List.all_nil, Bool.and_true,
          AC0pCircuit.eval_var, Bool.and_eq_true]
        exact ⟨fun hz => ⟨h, hz.1, hz.2⟩, fun ⟨_, hz1, hz2⟩ => ⟨hz1, hz2⟩⟩
      · simp only [false_iff]
        rintro ⟨h', _, _⟩
        exact h h'
    have hcard_eq :
        ((List.finRange n).filter (fun a =>
          match mulBitAC02Term n k a with | some b => b.eval z | none => false)).length =
        (Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1.val + p.2.val = k ∧ z ⟨p.1.val, by omega⟩ = true ∧
            z ⟨n + p.2.val, by omega⟩ = true)).card := by
      rw [hlen_card]
      refine Finset.card_bij (fun i hi =>
          (i, ⟨k - i.val, (Finset.mem_filter.mp hi).2.choose.2⟩)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨h, hz1, hz2⟩
        exact ⟨by omega, hz1, hz2⟩
      · intro i₁ _ i₂ _ h
        exact (Prod.mk.inj h).1
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 : p.1.val ≤ k := by omega
        have h2 : k - p.1.val < n := by omega
        have hp2 : p.2 = ⟨k - p.1.val, h2⟩ := Fin.ext (by simp; omega)
        refine ⟨p.1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨h1, h2⟩, hp.2.1, ?_⟩
          simpa [hp2] using hp.2.2
        · ext
          · rfl
          · simp; omega
    convert congrArg (fun c => c % 2 ≠ 0) hcard_eq
    rename_i a
    cases mulBitAC02Term n k a <;> rfl
  · simp only [mulBitAC02Circuit, AC0pCircuit.depth]
    have hdl : AC0pCircuit.depthList ((List.finRange n).filterMap (mulBitAC02Term n k)) ≤ 1 := by
      refine AC0pCircuit.depthList_le ?_
      intro c hc
      rcases List.mem_filterMap.mp hc with ⟨i, _, hi⟩
      unfold mulBitAC02Term at hi
      split_ifs at hi with h
      cases hi
      simp [AC0pCircuit.depth, AC0pCircuit.depthList]
    omega
  · simp only [mulBitAC02Circuit, AC0pCircuit.size_modq]
    have hterm : ∀ c ∈ (List.finRange n).filterMap (mulBitAC02Term n k), c.size ≤ 1 := by
      intro c hc
      rcases List.mem_filterMap.mp hc with ⟨i, _, hi⟩
      unfold mulBitAC02Term at hi
      split_ifs at hi with h
      cases hi
      simp [AC0pCircuit.size, AC0pCircuit.sizeList]
    have hsum : (((List.finRange n).filterMap (mulBitAC02Term n k)).map AC0pCircuit.size).sum ≤
        ((List.finRange n).filterMap (mulBitAC02Term n k)).length := by
      calc
        _ ≤ (((List.finRange n).filterMap (mulBitAC02Term n k)).map (fun _ => 1)).sum :=
          List.sum_le_sum (fun c hc => hterm c hc)
        _ = ((List.finRange n).filterMap (mulBitAC02Term n k)).length := by simp
    have hlen : ((List.finRange n).filterMap (mulBitAC02Term n k)).length ≤ n := by
      calc
        _ ≤ (List.finRange n).length := List.length_filterMap_le _ _
        _ = n := List.length_finRange
    omega

/-! ### 7B. Binary Integer Addition `IntAdd_n ∈ AC⁰` (Explicit Carry-Lookahead Adder) -/

/-- Natural number encoded by a little-endian `n`-bit Boolean vector `∑ x_i 2^i`. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- Bit `i` of `x : Fin n → Bool`, zero-padded for `i ≥ n`. -/
def bitAt {n : ℕ} (x : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then x ⟨i, h⟩ else false

/-- Low-`k`-bit prefix integer value `∑_{i < k} bitAt x i * 2^i`. -/
def prefixVal {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if bitAt x i then 2 ^ i else 0

theorem prefixVal_zero {n : ℕ} (x : Fin n → Bool) : prefixVal x 0 = 0 := rfl

theorem prefixVal_succ {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    prefixVal x (k + 1) = prefixVal x k + if bitAt x k then 2 ^ k else 0 := by
  simp [prefixVal, Finset.sum_range_succ]

theorem prefixVal_lt_pow {n : ℕ} (x : Fin n → Bool) (k : ℕ) : prefixVal x k < 2 ^ k := by
  induction k with
  | zero => simp [prefixVal]
  | succ k ih =>
    rw [prefixVal_succ, pow_succ]
    cases bitAt x k <;> simp <;> omega

theorem prefixVal_full {n : ℕ} (x : Fin n → Bool) : prefixVal x n = bitsToNat x := by
  rw [prefixVal, bitsToNat]
  symm
  refine Finset.sum_nbij (fun i : Fin n => i.val) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr i.isLt
  · intro i₁ _ i₂ _ h; exact Fin.ext h
  · intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    exact ⟨⟨j, hj'⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    simp [bitAt, i.isLt]

theorem prefixVal_split {n : ℕ} (x : Fin n → Bool) {k m : ℕ} (hkm : k ≤ m) :
    prefixVal x m = prefixVal x k +
      2 ^ k * (∑ j ∈ Finset.range (m - k), if bitAt x (k + j) then 2 ^ j else 0) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  rw [Nat.add_sub_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, prefixVal_succ, ih, Finset.sum_range_succ, mul_add]
    have hterm : 2 ^ k * (if bitAt x (k + r) then 2 ^ r else 0) =
        if bitAt x (k + r) then 2 ^ (k + r) else 0 := by
      cases bitAt x (k + r) <;> simp [pow_add]
    omega

/-- Bit `k` of binary integer sum `bitsToNat a + bitsToNat b`. -/
def intAddBit (n k : ℕ) (a b : Fin n → Bool) : Bool :=
  decide (((bitsToNat a + bitsToNat b) / 2 ^ k) % 2 ≠ 0)

/-- Flat `2n`-input version of `intAddBit n k`. -/
def intAddFnBit (n k : ℕ) (z : Fin (n + n) → Bool) : Bool :=
  intAddBit n k (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd n j))

/-- Carry-lookahead Boolean predicate: carry into bit `k` of `a + b`. -/
def carryLookaheadBool {n : ℕ} (a b : Fin n → Bool) (k : ℕ) : Bool :=
  (List.range k).any (fun i =>
    (bitAt a i && bitAt b i) &&
    ((List.range (k - i - 1)).all (fun t => bitAt a (i + 1 + t) || bitAt b (i + 1 + t))))

theorem carryLookaheadBool_succ {n : ℕ} (a b : Fin n → Bool) (k : ℕ) :
    carryLookaheadBool a b (k + 1) =
      ((bitAt a k && bitAt b k) ||
        ((bitAt a k || bitAt b k) && carryLookaheadBool a b k)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [carryLookaheadBool, List.any_eq_true, List.mem_range, List.all_eq_true,
    Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi, ⟨ha, hb⟩, hprop⟩
    by_cases hik : i = k
    · subst hik; exact Or.inl ⟨ha, hb⟩
    · have hik_lt : i < k := by omega
      refine Or.inr ⟨?_, ⟨i, hik_lt, ⟨ha, hb⟩, fun t ht => ?_⟩⟩
      · have hlast := hprop (k - i - 1) (by omega)
        have heq : i + 1 + (k - i - 1) = k := by omega
        simpa [heq] using hlast
      · exact hprop t (by omega)
  · rintro (⟨ha, hb⟩ | ⟨hpk, ⟨i, hi, ⟨ha, hb⟩, hprop⟩⟩)
    · refine ⟨k, by omega, ⟨ha, hb⟩, fun t ht => by omega⟩
    · refine ⟨i, by omega, ⟨ha, hb⟩, fun t ht => ?_⟩
      by_cases hlast : t = k - i - 1
      · subst hlast
        have heq : i + 1 + (k - i - 1) = k := by omega
        simpa [heq] using hpk
      · exact hprop t (by omega)

theorem prefixVal_add_div_pow {n : ℕ} (a b : Fin n → Bool) (k : ℕ) :
    (prefixVal a k + prefixVal b k) / 2 ^ k = if carryLookaheadBool a b k then 1 else 0 := by
  induction k with
  | zero => simp [prefixVal, carryLookaheadBool]
  | succ k ih =>
    rw [prefixVal_succ, prefixVal_succ, carryLookaheadBool_succ]
    have hlt_a := prefixVal_lt_pow a k
    have hlt_b := prefixVal_lt_pow b k
    have hpow_pos : 0 < 2 ^ k := by positivity
    have hsplit : (prefixVal a k + (if bitAt a k then 2 ^ k else 0)) +
        (prefixVal b k + (if bitAt b k then 2 ^ k else 0)) =
        (prefixVal a k + prefixVal b k) +
          ((if bitAt a k then 1 else 0) + (if bitAt b k then 1 else 0)) * 2 ^ k := by
      cases bitAt a k <;> cases bitAt b k <;> simp <;> ring
    rw [hsplit, pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpow_pos, ih]
    cases bitAt a k <;> cases bitAt b k <;> cases carryLookaheadBool a b k <;> decide

theorem intAddBit_eq_xor3 {n k : ℕ} (hk : k ≤ n) (a b : Fin n → Bool) :
    intAddBit n k a b =
      xor (xor (bitAt a k) (bitAt b k)) (carryLookaheadBool a b k) := by
  simp only [intAddBit]
  rw [← prefixVal_full a, ← prefixVal_full b, prefixVal_split a hk, prefixVal_split b hk]
  have hpow_pos : 0 < 2 ^ k := by positivity
  set ha := ∑ j ∈ Finset.range (n - k), if bitAt a (k + j) then 2 ^ j else 0
  set hb := ∑ j ∈ Finset.range (n - k), if bitAt b (k + j) then 2 ^ j else 0
  have hrearr : (prefixVal a k + 2 ^ k * ha) + (prefixVal b k + 2 ^ k * hb) =
      (prefixVal a k + prefixVal b k) + (ha + hb) * 2 ^ k := by ring
  rw [hrearr, Nat.add_mul_div_right _ _ hpow_pos, prefixVal_add_div_pow]
  have ha_mod : ha % 2 = if bitAt a k then 1 else 0 := by
    by_cases hkn : k < n
    · have hsub : n - k = (n - k - 1) + 1 := by omega
      have hha : ha = (if bitAt a k then 1 else 0) +
          2 * (∑ j ∈ Finset.range (n - k - 1), if bitAt a (k + 1 + j) then 2 ^ j else 0) := by
        change (∑ j ∈ Finset.range (n - k), if bitAt a (k + j) then 2 ^ j else 0) = _
        conv_lhs => rw [hsub, Finset.sum_range_succ']
        simp only [add_zero, pow_zero]
        have hstep : ∀ j ∈ Finset.range (n - k - 1),
            (if bitAt a (k + (j + 1)) then 2 ^ (j + 1) else 0) =
            2 * (if bitAt a (k + 1 + j) then 2 ^ j else 0) := by
          intro j _
          have heq : k + (j + 1) = k + 1 + j := by omega
          rw [heq]
          cases bitAt a (k + 1 + j) <;> simp [pow_succ, mul_comm]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        omega
      rw [hha]
      cases bitAt a k <;> simp
    · have hsub : n - k = 0 := by omega
      have hba : bitAt a k = false := by simp [bitAt, hkn]
      have hha0 : ha = 0 := by
        change (∑ j ∈ Finset.range (n - k), if bitAt a (k + j) then 2 ^ j else 0) = 0
        rw [hsub]; simp
      rw [hha0, hba]; rfl
  have hb_mod : hb % 2 = if bitAt b k then 1 else 0 := by
    by_cases hkn : k < n
    · have hsub : n - k = (n - k - 1) + 1 := by omega
      have hhb : hb = (if bitAt b k then 1 else 0) +
          2 * (∑ j ∈ Finset.range (n - k - 1), if bitAt b (k + 1 + j) then 2 ^ j else 0) := by
        change (∑ j ∈ Finset.range (n - k), if bitAt b (k + j) then 2 ^ j else 0) = _
        conv_lhs => rw [hsub, Finset.sum_range_succ']
        simp only [add_zero, pow_zero]
        have hstep : ∀ j ∈ Finset.range (n - k - 1),
            (if bitAt b (k + (j + 1)) then 2 ^ (j + 1) else 0) =
            2 * (if bitAt b (k + 1 + j) then 2 ^ j else 0) := by
          intro j _
          have heq : k + (j + 1) = k + 1 + j := by omega
          rw [heq]
          cases bitAt b (k + 1 + j) <;> simp [pow_succ, mul_comm]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
        omega
      rw [hhb]
      cases bitAt b k <;> simp
    · have hsub : n - k = 0 := by omega
      have hbb : bitAt b k = false := by simp [bitAt, hkn]
      have hhb0 : hb = 0 := by
        change (∑ j ∈ Finset.range (n - k), if bitAt b (k + j) then 2 ^ j else 0) = 0
        rw [hsub]; simp
      rw [hhb0, hbb]; rfl
  have hmod_sum : ((if carryLookaheadBool a b k then 1 else 0) + (ha + hb)) % 2 =
      ((if carryLookaheadBool a b k then 1 else 0) + (ha % 2 + hb % 2)) % 2 := by omega
  rw [hmod_sum, ha_mod, hb_mod]
  cases bitAt a k <;> cases bitAt b k <;> cases carryLookaheadBool a b k <;> decide

/-- Helper leaf widgets for `AC0Circuit (n + n)`. -/
def varA (n i : ℕ) : AC0Circuit (n + n) :=
  if h : i < n then AC0Circuit.var (Fin.castAdd n ⟨i, h⟩) else AC0Circuit.const false

def varB (n i : ℕ) : AC0Circuit (n + n) :=
  if h : i < n then AC0Circuit.var (Fin.natAdd n ⟨i, h⟩) else AC0Circuit.const false

theorem eval_varA (n i : ℕ) (z : Fin (n + n) → Bool) :
    (varA n i).eval z = bitAt (fun idx : Fin n => z ⟨idx.val, by omega⟩) i := by
  unfold varA bitAt
  split_ifs <;> rfl

theorem eval_varB (n i : ℕ) (z : Fin (n + n) → Bool) :
    (varB n i).eval z = bitAt (fun idx : Fin n => z ⟨n + idx.val, by omega⟩) i := by
  unfold varB bitAt
  split_ifs <;> rfl

theorem depth_varA (n i : ℕ) : (varA n i).depth = 0 := by
  unfold varA; split_ifs <;> rfl

theorem depth_varB (n i : ℕ) : (varB n i).depth = 0 := by
  unfold varB; split_ifs <;> rfl

theorem size_varA (n i : ℕ) : (varA n i).size = 0 := by
  unfold varA; split_ifs <;> rfl

theorem size_varB (n i : ℕ) : (varB n i).size = 0 := by
  unfold varB; split_ifs <;> rfl

/-- Depth-`≤ 3`, quadratic-size `AC⁰` carry-lookahead circuit for carry into bit `k`. -/
def carryAC0Circuit (n k : ℕ) : AC0Circuit (n + n) :=
  AC0Circuit.or ((List.range k).map (fun i =>
    AC0Circuit.and (varA n i :: varB n i ::
      ((List.range (k - i - 1)).map (fun t =>
        AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)])))))

/-- Constant-depth 3-input XOR gadget in `AC⁰` (4-term DNF, depth `+2`). -/
def xor3AC0Circuit {m : ℕ} (c₁ c₂ c₃ : AC0Circuit m) : AC0Circuit m :=
  AC0Circuit.or [
    AC0Circuit.and [c₁, .not c₂, .not c₃],
    AC0Circuit.and [.not c₁, c₂, .not c₃],
    AC0Circuit.and [.not c₁, .not c₂, c₃],
    AC0Circuit.and [c₁, c₂, c₃]
  ]

/-- Explicit constant-depth (`≤ 5`), quadratic-size (`≤ 16 * (n + 1)^2`) `AC⁰` carry-lookahead
circuit computing output bit `k` of `n`-bit binary integer addition `IntAdd_n`. -/
def intAddAC0Circuit (n k : ℕ) : AC0Circuit (n + n) :=
  xor3AC0Circuit (varA n k) (varB n k) (carryAC0Circuit n k)

private theorem ac0_eval_or {m : ℕ} (cs : List (AC0Circuit m)) (x : Fin m → Bool) :
    (AC0Circuit.or cs).eval x = cs.any (fun c => c.eval x) := by
  simp [AC0Circuit.eval, AC0Circuit.evalList_eq_map, List.any_map]

private theorem ac0_eval_and {m : ℕ} (cs : List (AC0Circuit m)) (x : Fin m → Bool) :
    (AC0Circuit.and cs).eval x = cs.all (fun c => c.eval x) := by
  simp [AC0Circuit.eval, AC0Circuit.evalList_eq_map, List.all_map]

private theorem ac0_sizeList_eq_sum {m : ℕ} (cs : List (AC0Circuit m)) :
    AC0Circuit.sizeList cs = (cs.map AC0Circuit.size).sum := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [AC0Circuit.sizeList, ih]

private theorem ac0_depthList_le {m : ℕ} {cs : List (AC0Circuit m)} {B : ℕ}
    (h : ∀ c ∈ cs, c.depth ≤ B) : AC0Circuit.depthList cs ≤ B := by
  induction cs with
  | nil => simp [AC0Circuit.depthList]
  | cons c tl ih =>
    simp only [AC0Circuit.depthList]
    exact max_le (h c (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem eval_carryAC0Circuit (n k : ℕ) (z : Fin (n + n) → Bool) :
    (carryAC0Circuit n k).eval z =
      carryLookaheadBool
        (fun idx : Fin n => z ⟨idx.val, by omega⟩)
        (fun idx : Fin n => z ⟨n + idx.val, by omega⟩) k := by
  simp only [carryAC0Circuit, carryLookaheadBool, ac0_eval_or, List.any_map, Function.comp_def]
  congr 1
  funext i
  simp only [ac0_eval_and, List.all_cons, eval_varA, eval_varB, List.all_map, Function.comp_def,
    Bool.and_assoc]
  congr 2
  congr 1
  funext t
  simp [ac0_eval_or, eval_varA, eval_varB]

theorem depth_carryAC0Circuit_le (n k : ℕ) : (carryAC0Circuit n k).depth ≤ 3 := by
  simp only [carryAC0Circuit, AC0Circuit.depth]
  have h1 : AC0Circuit.depthList ((List.range k).map (fun i =>
      AC0Circuit.and (varA n i :: varB n i ::
        ((List.range (k - i - 1)).map (fun t =>
          AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)]))))) ≤ 2 := by
    refine ac0_depthList_le ?_
    intro c hc
    rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
    simp only [AC0Circuit.depth, AC0Circuit.depthList, depth_varA, depth_varB, Nat.zero_max]
    have h2 : AC0Circuit.depthList ((List.range (k - i - 1)).map (fun t =>
        AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)])) ≤ 1 := by
      refine ac0_depthList_le ?_
      intro c' hc'
      rcases List.mem_map.mp hc' with ⟨t, _, rfl⟩
      simp [AC0Circuit.depth, AC0Circuit.depthList, depth_varA, depth_varB]
    omega
  omega

theorem size_carryAC0Circuit_le (n k : ℕ) : (carryAC0Circuit n k).size ≤ 1 + k * (k + 1) := by
  let f : ℕ → AC0Circuit (n + n) := fun i =>
    AC0Circuit.and (varA n i :: varB n i ::
      ((List.range (k - i - 1)).map (fun t =>
        AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)])))
  have hterm : ∀ i ∈ List.range k, (f i).size ≤ k + 1 := by
    intro i hi
    simp only [List.mem_range] at hi
    let g : ℕ → AC0Circuit (n + n) := fun t =>
      AC0Circuit.or [varA n (i + 1 + t), varB n (i + 1 + t)]
    have hg : ∀ t ∈ List.range (k - i - 1), (g t).size = 1 := by
      intro t _
      simp [g, AC0Circuit.size, AC0Circuit.sizeList, size_varA, size_varB]
    have hsum_inner : ((List.range (k - i - 1)).map (fun t => (g t).size)).sum = k - i - 1 := by
      rw [List.map_congr_left hg]
      simp
    have hfi : (f i).size = 1 + ((List.range (k - i - 1)).map (fun t => (g t).size)).sum := by
      simp [f, g, AC0Circuit.size, ac0_sizeList_eq_sum, size_varA, size_varB, List.map_map,
        Function.comp_def]
    omega
  have hsum : ((List.range k).map (fun i => (f i).size)).sum ≤ k * (k + 1) := by
    calc
      _ ≤ ((List.range k).map (fun _ => k + 1)).sum := List.sum_le_sum hterm
      _ = k * (k + 1) := by simp
  have hcarry : (carryAC0Circuit n k).size = 1 + ((List.range k).map (fun i => (f i).size)).sum := by
    simp [carryAC0Circuit, f, AC0Circuit.size, ac0_sizeList_eq_sum, List.map_map, Function.comp_def]
  omega

theorem eval_xor3AC0Circuit {m : ℕ} (c₁ c₂ c₃ : AC0Circuit m) (x : Fin m → Bool) :
    (xor3AC0Circuit c₁ c₂ c₃).eval x = xor (xor (c₁.eval x) (c₂.eval x)) (c₃.eval x) := by
  simp only [xor3AC0Circuit, AC0Circuit.eval, AC0Circuit.evalList, List.any_cons, List.any_nil,
    List.all_cons, List.all_nil, id_eq, Bool.or_false, Bool.and_true]
  cases c₁.eval x <;> cases c₂.eval x <;> cases c₃.eval x <;> decide

/-- **HONEST CLASSIFICATION THEOREM (`IntAdd_n ∈ AC⁰`):**
2-operand `n`-bit binary integer addition IS in `AC⁰` (via carry-lookahead): for every `n` and
every output bit `k ≤ n`, `intAddAC0Circuit n k` is a `MOD_q`-free `AC⁰` circuit of constant
depth `≤ 5` and quadratic size `≤ 16 * (n + 1) ^ 2` computing `intAddFnBit n k` exactly. -/
theorem intAdd_in_ac0 (n k : ℕ) (hk : k ≤ n) :
    (∀ z : Fin (n + n) → Bool, (intAddAC0Circuit n k).eval z = intAddFnBit n k z) ∧
    (intAddAC0Circuit n k).depth ≤ 5 ∧
    (intAddAC0Circuit n k).size ≤ 16 * (n + 1) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    simp only [intAddAC0Circuit, eval_xor3AC0Circuit, eval_varA, eval_varB,
      eval_carryAC0Circuit, intAddFnBit]
    exact (intAddBit_eq_xor3 hk _ _).symm
  · have hc := depth_carryAC0Circuit_le n k
    simp only [intAddAC0Circuit, xor3AC0Circuit, AC0Circuit.depth, AC0Circuit.depthList,
      depth_varA, depth_varB]
    omega
  · have hc := size_carryAC0Circuit_le n k
    have hk_le : k * (k + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul hk (Nat.add_le_add_right hk 1)
    simp only [intAddAC0Circuit, xor3AC0Circuit, AC0Circuit.size, AC0Circuit.sizeList,
      size_varA, size_varB]
    nlinarith

/-! ### 7C. Iterated Addition / `PopCount_n` (`PopCount_n ∉ AC⁰[p]` & `PopCount_n ∉ AC⁰[2]`) -/

/-- Bit `j` of the binary representation of `hammingWeight x` (`PopCount_n`). -/
def popCountBit (n j : ℕ) (x : Fin n → Bool) : Bool :=
  decide (((hammingWeight x) / 2 ^ j) % 2 ≠ 0)

theorem popCountBit_zero (n : ℕ) (x : Fin n → Bool) :
    popCountBit n 0 x = parityFn n x := by
  simp [popCountBit, parityFn, modqFn]

theorem popCountBit_msb_eq_maj {t : ℕ} (ht : 1 ≤ t) (x : Fin (2 ^ t - 1) → Bool) :
    popCountBit (2 ^ t - 1) (t - 1) x = majFn (2 ^ t - 1) x := by
  simp only [popCountBit, majFn]
  have hw_le : hammingWeight x ≤ 2 ^ t - 1 := by
    calc
      hammingWeight x ≤ Fintype.card (Fin (2 ^ t - 1)) := Finset.card_le_univ _
      _ = 2 ^ t - 1 := Fintype.card_fin _
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have ht1 : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht1, pow_succ, mul_comm]
  have hpos : 0 < 2 ^ (t - 1) := by positivity
  by_cases hge : 2 ^ (t - 1) ≤ hammingWeight x
  · have hdiv : hammingWeight x / 2 ^ (t - 1) = 1 := by
      have h1 : 1 ≤ hammingWeight x / 2 ^ (t - 1) :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : hammingWeight x / 2 ^ (t - 1) < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    have hmaj : (2 ^ t - 1) / 2 < hammingWeight x := by omega
    simp [hdiv, hmaj]
  · have hdiv : hammingWeight x / 2 ^ (t - 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hmaj : ¬ ((2 ^ t - 1) / 2 < hammingWeight x) := by omega
    simp [hdiv, hmaj]

/-- **`PopCount_n ∉ AC⁰[p]` (Odd Primes `p`, Quantitative Exponential Bound):**
For every odd prime `p`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit p n` computing bit `0` of
`PopCount_n`: whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n`, **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_popCount_lsb_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = popCountBit n 0 x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size :=
  ac0p_parity_exponential_lower_bound p ℓ hp hℓ hn C
    (fun x => by rw [hcomp, popCountBit_zero]) hcond

/-- **`PopCount_m ∉ AC⁰[2]` (Breaking `AC⁰[2]` WITH `XOR` Gates — Quantitative Exponential Bound):**
For `t ≥ 1`, `m = 2 ^ t - 1`, `2 * (n + 1) ≤ m`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit 2 m`
computing MSB bit `t - 1` of `PopCount_m`: whenever `16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n`,
**`2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2))`**. -/
theorem ac0_2_popCount_msb_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {t n : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ 2 ^ t - 1) (C : AC0pCircuit 2 (2 ^ t - 1))
    (hcomp : ∀ x : Fin (2 ^ t - 1) → Bool, C.eval x = popCountBit (2 ^ t - 1) (t - 1) x)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) :=
  ac0_2_maj_exponential_lower_bound ℓ hℓ hn hm C
    (fun x => by rw [hcomp, popCountBit_msb_eq_maj ht]) hcond

/-! ### 7D. Binary Integer Multiplication `IntMul_N` (`IntMul_N ∉ AC⁰[p]` AND `IntMul_N ∉ AC⁰[2]`) -/

/-- Output bit `k` of `N`-bit binary integer multiplication `bitsToNat a * bitsToNat b`. -/
def intMulBit (N k : ℕ) (a b : Fin N → Bool) : Bool :=
  decide (((bitsToNat a * bitsToNat b) / 2 ^ k) % 2 ≠ 0)

/-- Flat `2N`-input version of `intMulBit N k` matching `AC0pCircuit q (N + N)`. -/
def intMulFnBit (N k : ℕ) (z : Fin (N + N) → Bool) : Bool :=
  intMulBit N k (fun i => z (Fin.castAdd N i)) (fun j => z (Fin.natAdd N j))

/-- Base-`B` digit uniqueness: if every digit `c k < B`, then dividing `∑_{k < K} c_k B^k`
by `B^r` and taking `% B` recovers `c r` EXACTLY. -/
theorem base_digit_extract {B K r : ℕ} (hB : 2 ≤ B) (hr : r < K)
    (c : ℕ → ℕ) (hc : ∀ k < K, c k < B) :
    ((∑ k ∈ Finset.range K, c k * B ^ k) / B ^ r) % B = c r := by
  have hlo_lt : ∀ m ≤ K, ∑ k ∈ Finset.range m, c k * B ^ k < B ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih (by omega)
      have hcm : c m ≤ B - 1 := by have := hc m (by omega); omega
      have h2 : c m * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right _ hcm
      have h3 : (B - 1) * B ^ m + B ^ m = B ^ m * B := by
        cases B with
        | zero => omega
        | succ B' => simp [Nat.add_mul, mul_comm]
      omega
  have hlo : ∑ k ∈ Finset.range r, c k * B ^ k < B ^ r := hlo_lt r (by omega)
  have hsplit_all : ∀ m, r + 1 ≤ m →
      ∑ k ∈ Finset.range m, c k * B ^ k =
        (∑ k ∈ Finset.range r, c k * B ^ k) +
        (c r + B * (∑ j ∈ Finset.range (m - (r + 1)), c (r + 1 + j) * B ^ j)) * B ^ r := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero =>
      simp only [add_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        mul_zero, add_zero]
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hpow : B ^ (r + 1 + d) = B * B ^ d * B ^ r := by
        rw [show r + 1 + d = (1 + d) + r by omega, pow_add, pow_add, pow_one]
      rw [hpow]
      ring
  rw [hsplit_all K (by omega)]
  have hBr_pos : 0 < B ^ r := by positivity
  rw [Nat.add_mul_div_right _ _ hBr_pos, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc r hr)]

/-- Spaced-block restriction embedding `x : Fin m → Bool` into `2N` bits of `IntMul_N`
(with `m * t ≤ N`): `A(x) = ∑_{i < m} x_i 2^{i t}` and `B = ∑_{j < m} 2^{j t}`. -/
def spacedMulRestrict (N m t : ℕ) : Fin (N + N) → Fin m ⊕ Bool :=
  fun idx =>
    if idx.val < N then
      if h : idx.val % t = 0 ∧ idx.val / t < m then
        Sum.inl ⟨idx.val / t, h.2⟩
      else
        Sum.inr false
    else
      let j := idx.val - N
      if j % t = 0 ∧ j / t < m then Sum.inr true else Sum.inr false

theorem bitsToNat_spacedA {N m t : ℕ} (ht : 1 ≤ t) (hmt : m * t ≤ N) (x : Fin m → Bool) :
    bitsToNat (fun idx : Fin N =>
      AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨idx.val, by omega⟩) =
    ∑ i : Fin m, (if x i then 1 else 0) * (2 ^ t) ^ i.val := by
  rw [bitsToNat]
  let S : Finset (Fin N) := Finset.univ.filter (fun idx : Fin N => idx.val % t = 0 ∧ idx.val / t < m)
  have hsub : ∑ idx : Fin N,
        (if AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨idx.val, by omega⟩
          then 2 ^ idx.val else 0) =
      ∑ idx ∈ S,
        (if AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨idx.val, by omega⟩
          then 2 ^ idx.val else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) (fun idx _ hnot => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    simp [AC0pCircuit.applyRestrict, spacedMulRestrict, idx.isLt, hnot]
  rw [hsub]
  symm
  refine Finset.sum_nbij (fun i : Fin m => ⟨i.val * t, by nlinarith [i.isLt]⟩) ?_ ?_ ?_ ?_
  · intro i _
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.mul_mod_left i.val t, by rw [Nat.mul_div_left i.val (by omega)]; exact i.isLt⟩
  · intro i₁ _ i₂ _ h
    have hval : i₁.val * t = i₂.val * t := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hval)
  · intro idx hidx
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    refine ⟨⟨idx.val / t, hidx.2⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hidx.1))
  · intro i _
    have hlt : i.val * t < N := by nlinarith [i.isLt]
    have hcond : (i.val * t) % t = 0 ∧ (i.val * t) / t < m :=
      ⟨Nat.mul_mod_left i.val t, by rw [Nat.mul_div_left i.val (by omega)]; exact i.isLt⟩
    have hdiv : (⟨(i.val * t) / t, hcond.2⟩ : Fin m) = i :=
      Fin.ext (Nat.mul_div_left i.val (by omega))
    have happly : AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨i.val * t, by omega⟩ = x i := by
      simp [AC0pCircuit.applyRestrict, spacedMulRestrict, hlt, hcond, hdiv]
    simp only [happly]
    rw [mul_comm i.val t, pow_mul]
    cases x i <;> simp

theorem bitsToNat_spacedB {N m t : ℕ} (ht : 1 ≤ t) (hmt : m * t ≤ N) (x : Fin m → Bool) :
    bitsToNat (fun idx : Fin N =>
      AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨N + idx.val, by omega⟩) =
    ∑ j : Fin m, (2 ^ t) ^ j.val := by
  have heq : (fun idx : Fin N =>
        AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x ⟨N + idx.val, by omega⟩) =
      (fun idx : Fin N =>
        AC0pCircuit.applyRestrict (spacedMulRestrict N m t) (fun _ => true) ⟨idx.val, by omega⟩) := by
    funext idx
    have hge : ¬ (N + idx.val < N) := by omega
    have hsub : N + idx.val - N = idx.val := by omega
    simp only [AC0pCircuit.applyRestrict, spacedMulRestrict, hge, ↓reduceIte, hsub, idx.isLt]
    split_ifs <;> rfl
  rw [heq, bitsToNat_spacedA ht hmt (fun _ => true)]
  simp

/-- Exact base-`B` polynomial-product convolution identity for `bitsToNat_spacedA * bitsToNat_spacedB`. -/
theorem spaced_mul_conv_eq (m B : ℕ) (x : Fin m → Bool) :
    (∑ i : Fin m, (if x i then 1 else 0) * B ^ i.val) * (∑ j : Fin m, B ^ j.val) =
    ∑ k ∈ Finset.range (2 * m),
      (∑ i : Fin m, if i.val ≤ k ∧ k - i.val < m ∧ x i = true then 1 else 0) * B ^ k := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases hxi : x i with
  | false => simp
  | true =>
    simp only [↓reduceIte, one_mul, Finset.mul_sum, and_true]
    symm
    let S : Finset ℕ := (Finset.range (2 * m)).filter (fun k => i.val ≤ k ∧ k - i.val < m)
    have hsub : ∑ k ∈ Finset.range (2 * m), (if i.val ≤ k ∧ k - i.val < m then 1 else 0) * B ^ k =
        ∑ k ∈ S, B ^ k := by
      have h1 : ∀ k ∈ Finset.range (2 * m),
          (if i.val ≤ k ∧ k - i.val < m then 1 else 0) * B ^ k =
          if i.val ≤ k ∧ k - i.val < m then B ^ k else 0 := by
        intro k _; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    rw [hsub]
    symm
    refine Finset.sum_nbij (fun j : Fin m => i.val + j.val) ?_ ?_ ?_ ?_
    · intro j _
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      dsimp only at h
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨k - i.val, hk.2.2⟩, Finset.mem_univ _, by simp; omega⟩
    · intro j _
      rw [pow_add]

/-- **MASTER SPACED-BLOCK EXTRACTION LEMMA:**
For `1 ≤ t`, `1 ≤ m`, `m < 2 ^ t`, `m * t ≤ N`, and ANY `j < t`:
restricting `IntMul_N` via `spacedMulRestrict N m t` extracts **`popCountBit m j x`**
EXACTLY at output bit `(m - 1) * t + j`! -/
theorem intMulFnBit_spacedRestrict {N m t j : ℕ} (ht : 1 ≤ t) (hm1 : 1 ≤ m)
    (hmB : m < 2 ^ t) (hmt : m * t ≤ N) (hj : j < t) (x : Fin m → Bool) :
    intMulFnBit N ((m - 1) * t + j) (AC0pCircuit.applyRestrict (spacedMulRestrict N m t) x) =
      popCountBit m j x := by
  simp only [intMulFnBit, intMulBit, popCountBit, Fin.castAdd, Fin.castLE, Fin.natAdd]
  simp only [bitsToNat_spacedA ht hmt x, bitsToNat_spacedB ht hmt x, spaced_mul_conv_eq]
  set B := 2 ^ t
  set c : ℕ → ℕ := fun k => ∑ i : Fin m, if i.val ≤ k ∧ k - i.val < m ∧ x i = true then 1 else 0
  have hc_lt : ∀ k < 2 * m, c k < B := by
    intro k _
    have hle : c k ≤ m := by
      calc
        c k ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        _ = m := by simp
    omega
  have hc_mid : c (m - 1) = hammingWeight x := by
    simp only [c, hammingWeight, Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : i.val ≤ m - 1 := by omega
    have h2 : m - 1 - i.val < m := by omega
    simp [h1, h2]
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    simpa [B] using this
  have hblock : ((∑ k ∈ Finset.range (2 * m), c k * B ^ k) / B ^ (m - 1)) % B = hammingWeight x := by
    rw [base_digit_extract hB2 (by omega) c hc_lt, hc_mid]
  set P := ∑ k ∈ Finset.range (2 * m), c k * B ^ k
  set Q := P / B ^ (m - 1)
  set R := Q / B
  have hpow_split : 2 ^ ((m - 1) * t + j) = B ^ (m - 1) * 2 ^ j := by
    simp only [B, pow_add, ← pow_mul, mul_comm t (m - 1)]
  have hQ_decomp : Q = hammingWeight x + B * R := by
    have h := Nat.mod_add_div Q B
    rw [hblock] at h
    change hammingWeight x + B * R = Q at h
    exact h.symm
  have hB_factor : B = 2 ^ j * (2 * 2 ^ (t - j - 1)) := by
    have h1 : t = j + (1 + (t - j - 1)) := by omega
    calc
      B = 2 ^ (j + (1 + (t - j - 1))) := by simp only [B, ← h1]
      _ = 2 ^ j * (2 ^ 1 * 2 ^ (t - j - 1)) := by rw [pow_add, pow_add]
      _ = 2 ^ j * (2 * 2 ^ (t - j - 1)) := by rw [pow_one]
  have hdiv_eq : P / 2 ^ ((m - 1) * t + j) =
      hammingWeight x / 2 ^ j + 2 * (2 ^ (t - j - 1) * R) := by
    rw [hpow_split, ← Nat.div_div_eq_div_mul]
    change Q / 2 ^ j = _
    rw [hQ_decomp, hB_factor]
    have hrearr : hammingWeight x + 2 ^ j * (2 * 2 ^ (t - j - 1)) * R =
        hammingWeight x + (2 * (2 ^ (t - j - 1) * R)) * 2 ^ j := by ring
    rw [hrearr, Nat.add_mul_div_right _ _ (by positivity)]
  rw [hdiv_eq]
  have hmod : (hammingWeight x / 2 ^ j + 2 * (2 ^ (t - j - 1) * R)) % 2 =
      (hammingWeight x / 2 ^ j) % 2 := by omega
  rw [hmod]

/-- **FLAGSHIP PULLBACK C2 (`IntMul_N ∉ AC⁰[p]` — Quantitative Exponential Bound for Odd Primes):**
For every odd prime `p`, `1 ≤ t`, `1 ≤ m < 2 ^ t`, `m * t ≤ N`, `1 ≤ ℓ`, and
`C : AC0pCircuit p (N + N)` computing bit `(m - 1) * t` of `IntMul_N`:
whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ m`, **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_intMul_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {N m t : ℕ} (ht : 1 ≤ t) (hm1 : 1 ≤ m) (hmB : m < 2 ^ t) (hmt : m * t ≤ N)
    (C : AC0pCircuit p (N + N))
    (hcomp : ∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N ((m - 1) * t) z)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ m) :
    p ^ ℓ ≤ 8 * C.size := by
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = popCountBit m 0 x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp]
    simpa only [add_zero] using intMulFnBit_spacedRestrict ht hm1 hmB hmt (by omega : 0 < t) x
  have hdepth' : C'.depth ≤ C.depth := AC0pCircuit.depth_restrict_le _ C
  have hsize' : C'.size ≤ C.size := AC0pCircuit.size_restrict_le _ C
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase_pos : 1 ≤ (p - 1) * ℓ := Nat.mul_pos (by omega) hℓ
  have hcond' : 16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2 ≤ m := by
    calc
      16 * (((p - 1) * ℓ) ^ C'.depth) ^ 2
          ≤ 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase_pos hdepth') 2)
      _ ≤ m := hcond
  exact (ac0p_popCount_lsb_exponential_lower_bound p ℓ hp hℓ hm1 C' hcomp' hcond').trans
    (Nat.mul_le_mul_left 8 hsize')

/-- **FLAGSHIP PULLBACK C3 (`IntMul_N ∉ AC⁰[2]` — Quantitative Exponential Bound Breaking `XOR`!):**
Unlike carryless `Mul_n ∈ AC⁰[2]` and `IntAdd_n ∈ AC⁰`, binary integer multiplication
`IntMul_N` requires **EXPONENTIAL** size even in `AC⁰[2]` (with unbounded fan-in `XOR` gates!):
for `1 ≤ t`, `m = 2 ^ t - 1`, `m * t ≤ N`, `1 ≤ n`, `2 * (n + 1) ≤ m`, `1 ≤ ℓ`, and
`C : AC0pCircuit 2 (N + N)` computing bit `m * t - 1` of `IntMul_N`:
whenever `16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n`,
**`2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2))`**. -/
theorem ac0_2_intMul_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {N t n : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ 2 ^ t - 1)
    (hmt : (2 ^ t - 1) * t ≤ N) (C : AC0pCircuit 2 (N + N))
    (hcomp : ∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N ((2 ^ t - 1) * t - 1) z)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) := by
  set m := 2 ^ t - 1
  have hm1 : 1 ≤ m := by omega
  have hmB : m < 2 ^ t := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    omega
  have hbit_eq : (m - 1) * t + (t - 1) = m * t - 1 := by
    have hmul : (m - 1) * t + t = m * t := by
      calc (m - 1) * t + t = (m - 1 + 1) * t := by ring
      _ = m * t := by rw [Nat.sub_add_cancel hm1]
    omega
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = popCountBit m (t - 1) x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, ← hbit_eq]
    exact intMulFnBit_spacedRestrict ht hm1 hmB hmt (by omega) x
  have hdepth' : C'.depth ≤ C.depth := AC0pCircuit.depth_restrict_le _ C
  have hsize' : C'.size ≤ C.size := AC0pCircuit.size_restrict_le _ C
  have hcond' : 16 * (ℓ ^ (C'.depth + 2)) ^ 2 ≤ n := by
    calc
      16 * (ℓ ^ (C'.depth + 2)) ^ 2
          ≤ 16 * (ℓ ^ (C.depth + 2)) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
          (Nat.pow_le_pow_right hℓ (by omega)) 2)
      _ ≤ n := hcond
  have hbound := ac0_2_popCount_msb_exponential_lower_bound ℓ hℓ ht hn hm C' hcomp' hcond'
  have hmono : 16 * (2 + ((n + 1) / 3 + 1) * (2 * C'.size + 2)) ≤
      16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) := by
    refine Nat.mul_le_mul_left 16 (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) 2)
    omega
  exact hbound.trans hmono

/-- Helper picking a spaced-block parameter `t` for ANY sufficiently large `N`:
`(2 ^ t - 1) * t ≤ N`, `2 ^ t - 1 ≥ M`, and `N ≤ (2 ^ t - 1) ^ 3`. -/
private theorem exists_spaced_block_param (M : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ t : ℕ,
      2 ≤ t ∧ (2 ^ t - 1) * t ≤ N ∧ M ≤ 2 ^ t - 1 ∧ N ≤ (2 ^ t - 1) ^ 3 := by
  let t₀ := max 5 (M + 1)
  refine ⟨2 ^ (2 * t₀), fun N hN => ?_⟩
  let s := Nat.log 2 N
  let t := s / 2
  have hs_ge : 2 * t₀ ≤ s := Nat.le_log_of_pow_le (by norm_num) hN
  have ht_ge : t₀ ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have ht5 : 5 ≤ t := by omega
  have hN_ne : N ≠ 0 := by
    have hpos : 0 < 2 ^ (2 * t₀) := by positivity
    omega
  have hpow_le_N : 2 ^ s ≤ N := Nat.pow_log_le_self 2 hN_ne
  have hN_lt : N < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have ht_le_pow : t ≤ 2 ^ t := le_of_lt (Nat.lt_two_pow_self)
  have hmt : (2 ^ t - 1) * t ≤ N := by
    calc
      (2 ^ t - 1) * t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul (Nat.sub_le _ _) ht_le_pow
      _ = 2 ^ (2 * t) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ N := hpow_le_N
  have hm_ge : M ≤ 2 ^ t - 1 := by
    have h1 : t < 2 ^ t := Nat.lt_two_pow_self
    omega
  have hm_ge16 : 16 ≤ 2 ^ t - 1 := by
    have : 2 ^ 5 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht5
    omega
  have hN_le_cube : N ≤ (2 ^ t - 1) ^ 3 := by
    have h1 : N ≤ 2 ^ (2 * t + 2) := by
      have : s + 1 ≤ 2 * t + 2 := by omega
      exact (le_of_lt hN_lt).trans (Nat.pow_le_pow_right (by norm_num) this)
    have h2 : 2 ^ (2 * t + 2) = 4 * (2 ^ t) ^ 2 := by
      rw [pow_add, mul_comm 2 t, pow_mul, pow_two]; ring
    have h3 : 2 ^ t ≤ 2 * (2 ^ t - 1) := by omega
    have h4 : 4 * (2 ^ t) ^ 2 ≤ 16 * (2 ^ t - 1) ^ 2 := by nlinarith
    have h5 : 16 * (2 ^ t - 1) ^ 2 ≤ (2 ^ t - 1) ^ 3 := by
      have : (2 ^ t - 1) ^ 3 = (2 ^ t - 1) * (2 ^ t - 1) ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hm_ge16
    omega
  exact ⟨t, ht2, hmt, hm_ge, hN_le_cube⟩

/-- **`IntMul_N ∉ AC⁰[p]` (Universal Complexity-Class Separation for Every Odd Prime `p`):**
For every odd prime `p`, constant depth `d`, and polynomial degree `k`, there exists `N₀` such
that for ALL `N ≥ N₀`, there is an output bit `bit < 2 * N` of `IntMul_N` whose every depth-`≤ d`
`AC0pCircuit p (N + N)` has size `> N ^ k`. -/
theorem intMul_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit p (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size := by
  rcases parity_not_in_ac0p p hp d (3 * k) with ⟨M₀, hM₀⟩
  rcases exists_spaced_block_param (max 1 M₀) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨t, ht2, hmt, hm_ge, hN_cube⟩
  set m := 2 ^ t - 1
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm0 : M₀ ≤ m := le_trans (le_max_right _ _) hm_ge
  have hmB : m < 2 ^ t := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    omega
  have hbit_lt : (m - 1) * t < 2 * N := by
    have : (m - 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.sub_le m 1)
    have hpos : 1 ≤ m * t := Nat.mul_pos hm1 (by omega)
    omega
  refine ⟨(m - 1) * t, hbit_lt, fun C hdepth hcomp => ?_⟩
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = parityFn m x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, ← popCountBit_zero]
    simpa only [add_zero] using intMulFnBit_spacedRestrict (by omega) hm1 hmB hmt (by omega : 0 < t) x
  have hlt : m ^ (3 * k) < C'.size :=
    hM₀ m hm0 C' ((AC0pCircuit.depth_restrict_le _ C).trans hdepth) hcomp'
  have hpow : N ^ k ≤ m ^ (3 * k) := by
    calc
      N ^ k ≤ (m ^ 3) ^ k := Nat.pow_le_pow_left hN_cube k
      _ = m ^ (3 * k) := by rw [← pow_mul]
  exact lt_of_le_of_lt hpow (lt_of_lt_of_le hlt (AC0pCircuit.size_restrict_le _ C))

/-- **`IntMul_N ∉ AC⁰[2]` (Universal Complexity-Class Separation Breaking `XOR` Gates!):**
For every constant depth `d` and polynomial degree `k`, there exists `N₀` such that for ALL
`N ≥ N₀`, there is an output bit `bit < 2 * N` of `IntMul_N` whose every depth-`≤ d`
`AC0pCircuit 2 (N + N)` has size `> N ^ k`. -/
theorem intMul_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ bit < 2 * N, ∀ C : AC0pCircuit 2 (N + N), C.depth ≤ d →
      (∀ z : Fin (N + N) → Bool, C.eval z = intMulFnBit N bit z) → N ^ k < C.size := by
  rcases maj_not_in_ac0_2 d (3 * k) with ⟨M₀, hM₀⟩
  rcases exists_spaced_block_param (max 1 M₀) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨t, ht2, hmt, hm_ge, hN_cube⟩
  set m := 2 ^ t - 1
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm0 : M₀ ≤ m := le_trans (le_max_right _ _) hm_ge
  have hmB : m < 2 ^ t := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
    omega
  have hbit_eq : (m - 1) * t + (t - 1) = m * t - 1 := by
    have hmul : (m - 1) * t + t = m * t := by
      calc (m - 1) * t + t = (m - 1 + 1) * t := by ring
      _ = m * t := by rw [Nat.sub_add_cancel hm1]
    omega
  have hbit_lt : m * t - 1 < 2 * N := by
    have hpos : 1 ≤ m * t := Nat.mul_pos hm1 (by omega)
    omega
  refine ⟨m * t - 1, hbit_lt, fun C hdepth hcomp => ?_⟩
  let C' := C.restrict (spacedMulRestrict N m t)
  have hcomp' : ∀ x : Fin m → Bool, C'.eval x = majFn m x := by
    intro x
    rw [AC0pCircuit.eval_restrict, hcomp, ← hbit_eq, ← popCountBit_msb_eq_maj (by omega : 1 ≤ t)]
    exact intMulFnBit_spacedRestrict (by omega) hm1 hmB hmt (by omega) x
  have hlt : m ^ (3 * k) < C'.size :=
    hM₀ m hm0 C' ((AC0pCircuit.depth_restrict_le _ C).trans hdepth) hcomp'
  have hpow : N ^ k ≤ m ^ (3 * k) := by
    calc
      N ^ k ≤ (m ^ 3) ^ k := Nat.pow_le_pow_left hN_cube k
      _ = m ^ (3 * k) := by rw [← pow_mul]
  exact lt_of_le_of_lt hpow (lt_of_lt_of_le hlt (AC0pCircuit.size_restrict_le _ C))

end RazborovSmolenskyAC0p
