import B2SuperlinearDistinctness.CircuitOps

/-!
# Explicit Quadratic `B_2` Circuit Upper Bounds and Non-Constancy (`B2SuperlinearDistinctness.UpperBound`)

Proves:
- `elementDistinctness_b2_size_upper_bound`: for every `w : ℕ`, there exists a
  `B2Circuit (listBits w) 1` of size at most `4 * (listBits w) ^ 2` computing
  `elementDistinctness w` exactly (directly witnessing non-vacuity of Theorem 1).
- `paddedDistinctness_b2_size_upper_bound`: for every `n : ℕ`, there exists a
  `B2Circuit n 1` of size at most `4 * n ^ 2` computing `paddedDistinctness n` exactly
  (directly witnessing non-vacuity of Theorems 2–3 and membership in `SIZE(4 n^2)`).
- `paddedDistinctness_nonconstant`: for every `n ≥ 4`, `paddedDistinctness n` takes both
  `true` and `false`.

Batch circuit witnesses for Theorems 4–5 (which follow directly by parallel juxtaposition and
`B2Circuit.conjOutputs`) are not separately exported as headline theorems in `Challenge.lean`.
-/

namespace B2SuperlinearDistinctness

/-! ## Circuit Composition Helpers -/

private theorem exists_circuit_const (n : ℕ) (b : Bool) :
    ∃ C : B2Circuit n 1, C.size ≤ 0 ∧ ∀ x, C.eval x 0 = b :=
  ⟨⟨0, .empty, fun _ => .const b⟩, le_rfl, fun _ => rfl⟩

private theorem exists_circuit_input (n : ℕ) (i : Fin n) :
    ∃ C : B2Circuit n 1, C.size ≤ 0 ∧ ∀ x, C.eval x 0 = x i :=
  ⟨⟨0, .empty, fun _ => .input i⟩, le_rfl, fun _ => rfl⟩

private theorem exists_circuit_binop {n s₁ s₂ : ℕ} {f₁ f₂ : (Fin n → Bool) → Bool}
    (op : B2Op)
    (h₁ : ∃ C₁ : B2Circuit n 1, C₁.size ≤ s₁ ∧ ∀ x, C₁.eval x 0 = f₁ x)
    (h₂ : ∃ C₂ : B2Circuit n 1, C₂.size ≤ s₂ ∧ ∀ x, C₂.eval x 0 = f₂ x) :
    ∃ C : B2Circuit n 1, C.size ≤ s₁ + s₂ + 1 ∧ ∀ x, C.eval x 0 = op (f₁ x) (f₂ x) := by
  obtain ⟨C₁, hs₁, he₁⟩ := h₁
  obtain ⟨C₂, hs₂, he₂⟩ := h₂
  let P := C₁.program.append C₂.program
  let line : B2Gate n (C₁.size + C₂.size) :=
    ⟨op, (C₁.outputs 0).castLE (Nat.le_add_right C₁.size C₂.size), (C₂.outputs 0).shiftGate C₁.size⟩
  refine ⟨⟨C₁.size + C₂.size + 1, .gate P line, fun _ => .gate (Fin.last _)⟩, by dsimp; omega, ?_⟩
  intro x
  change (B2Program.gate P line).eval x (Fin.last _) = op (f₁ x) (f₂ x)
  rw [B2Program.eval_gate_last]
  have hL : P.trace x ((C₁.outputs 0).castLE (Nat.le_add_right C₁.size C₂.size)) = f₁ x := by
    rw [B2Program.trace_append_left]
    exact he₁ x
  have hR : P.trace x ((C₂.outputs 0).shiftGate C₁.size) = f₂ x := by
    rw [B2Program.trace_append_right]
    exact he₂ x
  rw [hL, hR]

private theorem exists_circuit_any_list {α : Type*} {n b : ℕ}
    (L : List α) (f : α → (Fin n → Bool) → Bool)
    (hf : ∀ a ∈ L, ∃ C : B2Circuit n 1, C.size ≤ b ∧ ∀ x, C.eval x 0 = f a x) :
    ∃ C : B2Circuit n 1, C.size ≤ L.length * (b + 1) ∧
      ∀ x, C.eval x 0 = decide (∃ a ∈ L, f a x = true) := by
  induction L with
  | nil =>
      refine ⟨⟨0, .empty, fun _ => .const false⟩, by simp, fun x => by simp [B2Circuit.eval, B2Program.trace]⟩
  | cons a tl ih =>
      have ha := hf a List.mem_cons_self
      have htl := ih (fun y hy => hf y (List.mem_cons_of_mem a hy))
      obtain ⟨C, hsz, he⟩ := exists_circuit_binop (· || ·) ha htl
      refine ⟨C, ?_, ?_⟩
      · simp only [List.length_cons]
        calc
          C.size ≤ b + tl.length * (b + 1) + 1 := hsz
          _ = (tl.length + 1) * (b + 1) := by ring
      · intro x
        rw [he x]
        apply Bool.eq_iff_iff.mpr
        simp [Bool.or_eq_true]

private theorem exists_circuit_all_list {α : Type*} {n b : ℕ}
    (L : List α) (f : α → (Fin n → Bool) → Bool)
    (hf : ∀ a ∈ L, ∃ C : B2Circuit n 1, C.size ≤ b ∧ ∀ x, C.eval x 0 = f a x) :
    ∃ C : B2Circuit n 1, C.size ≤ L.length * (b + 1) ∧
      ∀ x, C.eval x 0 = decide (∀ a ∈ L, f a x = true) := by
  induction L with
  | nil =>
      refine ⟨⟨0, .empty, fun _ => .const true⟩, by simp, fun x => by simp [B2Circuit.eval, B2Program.trace]⟩
  | cons a tl ih =>
      have ha := hf a List.mem_cons_self
      have htl := ih (fun y hy => hf y (List.mem_cons_of_mem a hy))
      obtain ⟨C, hsz, he⟩ := exists_circuit_binop (· && ·) ha htl
      refine ⟨C, ?_, ?_⟩
      · simp only [List.length_cons]
        calc
          C.size ≤ b + tl.length * (b + 1) + 1 := hsz
          _ = (tl.length + 1) * (b + 1) := by ring
      · intro x
        rw [he x]
        apply Bool.eq_iff_iff.mpr
        simp [Bool.and_eq_true]

/-! ## Pairwise Record Inequality and Distinctness Upper Bounds -/

private theorem recordIdx_lt (w : ℕ) (j : Fin (2 ^ w)) (k : Fin (2 * w)) :
    j.val * (2 * w) + k.val < listBits w := by
  have h1 : j.val * (2 * w) + k.val < (j.val + 1) * (2 * w) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left k.isLt _
  have h2 : (j.val + 1) * (2 * w) ≤ 2 ^ w * (2 * w) :=
    Nat.mul_le_mul_right (2 * w) j.isLt
  calc
    j.val * (2 * w) + k.val < (j.val + 1) * (2 * w) := h1
    _ ≤ 2 ^ w * (2 * w) := h2
    _ = listBits w := by unfold listBits; rw [Nat.mul_comm]

private theorem exists_circuit_record_ne (w : ℕ) (j₁ j₂ : Fin (2 ^ w)) :
    ∃ C : B2Circuit (listBits w) 1,
      C.size ≤ 4 * w ∧
      ∀ x, C.eval x 0 = decide (record w x j₁ ≠ record w x j₂) := by
  let bitDiff : Fin (2 * w) → (Fin (listBits w) → Bool) → Bool :=
    fun k x => xor (record w x j₁ k) (record w x j₂ k)
  have hbit : ∀ k ∈ List.finRange (2 * w),
      ∃ C : B2Circuit (listBits w) 1, C.size ≤ 1 ∧ ∀ x, C.eval x 0 = bitDiff k x := by
    intro k _
    have h1 := exists_circuit_input (listBits w) ⟨j₁.val * (2 * w) + k.val, recordIdx_lt w j₁ k⟩
    have h2 := exists_circuit_input (listBits w) ⟨j₂.val * (2 * w) + k.val, recordIdx_lt w j₂ k⟩
    exact exists_circuit_binop xor h1 h2
  obtain ⟨C, hsz, he⟩ := exists_circuit_any_list (List.finRange (2 * w)) bitDiff hbit
  refine ⟨C, ?_, ?_⟩
  · simpa [List.length_finRange, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      (show C.size ≤ (2 * w) * 2 by simpa [List.length_finRange] using hsz)
  · intro x
    rw [he x]
    apply Bool.eq_iff_iff.mpr
    have hxor : ∀ b₁ b₂ : Bool, (xor b₁ b₂ = true) ↔ b₁ ≠ b₂ := by decide
    simp only [decide_eq_true_eq, List.mem_finRange, true_and, ne_eq, funext_iff, not_forall,
      bitDiff, hxor]

/-- **Theorem 6 (Explicit quadratic `B_2` circuit upper bound for `elementDistinctness w`).**
For every `w : ℕ`, there exists a `B2Circuit (listBits w) 1` of size at most
`4 * (listBits w) ^ 2` computing `elementDistinctness w` exactly. -/
theorem elementDistinctness_b2_size_upper_bound (w : ℕ) :
    ∃ C : B2Circuit (listBits w) 1,
      C.size ≤ 4 * (listBits w) ^ 2 ∧
      ∀ x, C.eval x 0 = elementDistinctness w x := by
  by_cases hw : w = 0
  · subst hw
    refine ⟨⟨0, .empty, fun _ => .const true⟩, by simp [listBits], ?_⟩
    intro x
    change true = decide (Function.Injective (record 0 x))
    symm
    rw [decide_eq_true_eq]
    intro j₁ j₂ _
    ext
    have h1 := j₁.isLt
    have h2 := j₂.isLt
    omega
  · have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw
    let allPairs : List (Fin (2 ^ w) × Fin (2 ^ w)) :=
      ((List.finRange (2 ^ w)).flatMap (fun a =>
        (List.finRange (2 ^ w)).map (fun b => (a, b)))).filter (fun p => decide (p.1 ≠ p.2))
    let pairCheck : (Fin (2 ^ w) × Fin (2 ^ w)) → (Fin (listBits w) → Bool) → Bool :=
      fun p x => decide (record w x p.1 ≠ record w x p.2)
    have hpair : ∀ p ∈ allPairs,
        ∃ C : B2Circuit (listBits w) 1, C.size ≤ 4 * w ∧ ∀ x, C.eval x 0 = pairCheck p x := by
      intro p _
      exact exists_circuit_record_ne w p.1 p.2
    obtain ⟨C, hsz, he⟩ := exists_circuit_all_list allPairs pairCheck hpair
    refine ⟨C, ?_, ?_⟩
    · have hlen : allPairs.length ≤ (2 ^ w) * (2 ^ w) := by
        calc
          allPairs.length
              ≤ ((List.finRange (2 ^ w)).flatMap (fun a =>
                  (List.finRange (2 ^ w)).map (fun b => (a, b)))).length :=
            List.length_filter_le _ _
          _ = (2 ^ w) * (2 ^ w) := by
            simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
      have h4w : 4 * w + 1 ≤ 16 * w * w := by nlinarith
      calc
        C.size ≤ allPairs.length * (4 * w + 1) := hsz
        _ ≤ ((2 ^ w) * (2 ^ w)) * (16 * w * w) := Nat.mul_le_mul hlen h4w
        _ = 4 * (listBits w) ^ 2 := by unfold listBits; ring
    · intro x
      rw [he x]
      unfold elementDistinctness
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, allPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
        List.mem_finRange, true_and, pairCheck]
      constructor
      · intro h j₁ j₂ heq
        by_contra hne
        exact h (j₁, j₂) ⟨⟨j₁, j₂, rfl⟩, hne⟩ heq
      · intro h p hp heq
        exact hp.2 (h heq)

/-- **Theorem 7 (Explicit quadratic `B_2` circuit upper bound for `paddedDistinctness n`).**
For every `n : ℕ`, there exists a `B2Circuit n 1` of size at most `4 * n ^ 2` computing
`paddedDistinctness n` exactly (witnessing non-vacuity of Theorems 2–3 and membership in
`SIZE(4 n^2)`). -/
theorem paddedDistinctness_b2_size_upper_bound (n : ℕ) :
    ∃ C : B2Circuit n 1,
      C.size ≤ 4 * n ^ 2 ∧
      ∀ x, C.eval x 0 = paddedDistinctness n x := by
  let w := maxDistinctnessW n
  have hle : listBits w ≤ n := listBits_maxDistinctnessW_le n
  obtain ⟨C, hsz, he⟩ := elementDistinctness_b2_size_upper_bound w
  refine ⟨C.liftPrefix hle, ?_, ?_⟩
  · change C.size ≤ 4 * n ^ 2
    exact le_trans hsz (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2))
  · intro x
    rw [B2Circuit.eval_liftPrefix]
    exact he _

/-! ## Non-Constancy for All `n ≥ 4` -/

private theorem maxDistinctnessWAux_ge {n k w : ℕ} (hwk : w ≤ k) (hwn : listBits w ≤ n) :
    w ≤ maxDistinctnessWAux n k := by
  induction k with
  | zero =>
      have : w = 0 := Nat.eq_zero_of_le_zero hwk
      simp [this, maxDistinctnessWAux]
  | succ k ih =>
      unfold maxDistinctnessWAux
      split_ifs with h
      · exact hwk
      · have hne : w ≠ k + 1 := by
          intro heq
          subst heq
          exact h hwn
        exact ih (by omega)

theorem le_listBits (w : ℕ) : w ≤ listBits w := by
  unfold listBits
  have hp : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  nlinarith

theorem maxDistinctnessW_ge {n w : ℕ} (hwn : listBits w ≤ n) :
    w ≤ maxDistinctnessW n :=
  maxDistinctnessWAux_ge (le_trans (le_listBits w) hwn) hwn

/-- **Theorem 8 (Non-constancy for all `n ≥ 4`).**
For every `n ≥ 4`, `paddedDistinctness n` takes both values `true` and `false`. -/
theorem paddedDistinctness_nonconstant (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : Fin n → Bool, paddedDistinctness n x = true ∧ paddedDistinctness n y = false := by
  let w := maxDistinctnessW n
  have hw1 : 1 ≤ w := maxDistinctnessW_ge (by simpa [listBits] using hn)
  have h2w_pos : 0 < 2 * w := by omega
  let x : Fin n → Bool := fun i =>
    let q := i.val / (2 * w)
    let r := i.val % (2 * w)
    Nat.testBit q r
  let y : Fin n → Bool := fun _ => false
  refine ⟨x, y, ?_, ?_⟩
  · unfold paddedDistinctness elementDistinctness
    rw [decide_eq_true_eq]
    intro j₁ j₂ heq
    have hbit : ∀ r : ℕ, r < w → Nat.testBit j₁.val r = Nat.testBit j₂.val r := by
      intro r hr
      let k : Fin (2 * w) := ⟨r, by omega⟩
      have hk := congrFun heq k
      simp only [record, x] at hk
      have hdiv1 : (j₁.val * (2 * w) + r) / (2 * w) = j₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div h2w_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod1 : (j₁.val * (2 * w) + r) % (2 * w) = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : (j₂.val * (2 * w) + r) / (2 * w) = j₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div h2w_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod2 : (j₂.val * (2 * w) + r) % (2 * w) = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simpa [k, w, hdiv1, hmod1, hdiv2, hmod2] using hk
    ext
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < w
    · exact hbit r hr
    · have h1 : j₁.val < 2 ^ r := lt_of_lt_of_le j₁.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : j₂.val < 2 ^ r := lt_of_lt_of_le j₂.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  · unfold paddedDistinctness elementDistinctness
    rw [decide_eq_false_iff_not]
    intro hinj
    have h2 : 2 ≤ 2 ^ w := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw1
    let j₀ : Fin (2 ^ w) := ⟨0, by omega⟩
    let j₁ : Fin (2 ^ w) := ⟨1, by omega⟩
    have hrec : record w (fun i => y ⟨i.val, lt_of_lt_of_le i.isLt (listBits_maxDistinctnessW_le n)⟩) j₀ =
        record w (fun i => y ⟨i.val, lt_of_lt_of_le i.isLt (listBits_maxDistinctnessW_le n)⟩) j₁ := by
      funext k
      rfl
    have heq := hinj hrec
    have : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega

end B2SuperlinearDistinctness
