module

public import RazborovSmolenskyAC0p.SmolenskyRank

@[expose] public section

namespace RazborovSmolenskyAC0p

open scoped BigOperators

/-! ## Section 6: Flagship Theorems A & B (`Parity_n ∉ AC⁰[p]`, `MOD_3 ∉ AC⁰[2]`, `MAJ_n ∉ AC⁰[2]`) -/

/-! ### Pure-`ℕ` Exponential-vs-Polynomial Dominance Helper (Zero Floats, Zero Real Logs!) -/

/-- Pure integer proof that `2 ^ t` eventually dominates ANY polynomial `A * t ^ E`. -/
theorem exists_two_pow_gt_mul_pow (A E : ℕ) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, A * t ^ E < 2 ^ t := by
  induction E generalizing A with
  | zero =>
    refine ⟨A + 1, by omega, fun t ht => ?_⟩
    simp only [pow_zero, mul_one]
    exact lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := t)).le
  | succ E ih =>
    rcases ih (A * 3 ^ (E + 1)) with ⟨q₀, hq₀_pos, hq₀⟩
    refine ⟨2 * max q₀ 1, by omega, fun t ht => ?_⟩
    let q := t / 2
    have hq_ge : q₀ ≤ q := by omega
    have hq_pos : 1 ≤ q := by omega
    have ht_le : t ≤ 3 * q := by omega
    have hpow_le : t ^ (E + 1) ≤ (3 * q) ^ (E + 1) := Nat.pow_le_pow_left ht_le (E + 1)
    have h1 : A * 3 ^ (E + 1) * q ^ E < 2 ^ q := hq₀ q hq_ge
    have h2 : q < 2 ^ q := Nat.lt_two_pow_self
    have hmul : (A * 3 ^ (E + 1) * q ^ E) * q < 2 ^ q * 2 ^ q :=
      Nat.mul_lt_mul_of_lt_of_lt h1 h2
    calc
      A * t ^ (E + 1) ≤ A * (3 * q) ^ (E + 1) := Nat.mul_le_mul_left A hpow_le
      _ = (A * 3 ^ (E + 1) * q ^ E) * q := by rw [mul_pow, pow_succ]; ring
      _ < 2 ^ q * 2 ^ q := hmul
      _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Given any monotone unbounded polynomial ceiling `B(t) = c * (t + 1) ^ e` (`c ≥ 1, e ≥ 1`),
for all sufficiently large `n`, there exists `ℓ ≥ 1` with `B(ℓ - 1) ≤ n` and `M * n ^ k < p ^ ℓ`. -/
private theorem exists_large_param_for_poly_bound (p c e M k : ℕ)
    (hp : 2 ≤ p) (hc : 1 ≤ c) (he : 1 ≤ e) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ c * ℓ ^ e ≤ n ∧ M * n ^ k < p ^ ℓ := by
  have hA : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, (M * (2 ^ e * c) ^ k) * t ^ (e * k) < 2 ^ t :=
    exists_two_pow_gt_mul_pow (M * (2 ^ e * c) ^ k) (e * k)
  rcases hA with ⟨t₀, ht₀_pos, ht₀⟩
  refine ⟨max 1 (c * t₀ ^ e), le_max_left _ _, fun n hn => ?_⟩
  have hn_ge : c * t₀ ^ e ≤ n := le_trans (le_max_right _ _) hn
  -- Choose the largest `ℓ` in `{1, ..., n}` with `c * ℓ ^ e ≤ n`
  have hS_ne : ((Finset.range (n + 1)).filter (fun ℓ => c * ℓ ^ e ≤ n)).Nonempty := by
    refine ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn_ge⟩⟩
    have ht_le_pow : t₀ ≤ t₀ ^ e := Nat.le_self_pow (by omega) t₀
    have : t₀ ≤ c * t₀ ^ e := le_trans ht_le_pow (Nat.le_mul_of_pos_left _ hc)
    omega
  let S := (Finset.range (n + 1)).filter (fun ℓ => c * ℓ ^ e ≤ n)
  let ℓ := S.max' hS_ne
  have hℓ_mem : ℓ ∈ S := Finset.max'_mem S hS_ne
  have hℓ_le_n : c * ℓ ^ e ≤ n := (Finset.mem_filter.mp hℓ_mem).2
  have hℓ_ge_t₀ : t₀ ≤ ℓ := by
    refine Finset.le_max' S t₀ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn_ge⟩)
    have ht_le_pow : t₀ ≤ t₀ ^ e := Nat.le_self_pow (by omega) t₀
    have : t₀ ≤ c * t₀ ^ e := le_trans ht_le_pow (Nat.le_mul_of_pos_left _ hc)
    omega
  have hℓ_pos : 1 ≤ ℓ := le_trans ht₀_pos hℓ_ge_t₀
  have hn_lt_succ : n < c * (ℓ + 1) ^ e := by
    by_contra hle
    push Not at hle
    have hmem : ℓ + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle⟩
      have h1 : ℓ + 1 ≤ (ℓ + 1) ^ e := Nat.le_self_pow (by omega) (ℓ + 1)
      have h2 : ℓ + 1 ≤ c * (ℓ + 1) ^ e := le_trans h1 (Nat.le_mul_of_pos_left _ hc)
      omega
    have := Finset.le_max' S (ℓ + 1) hmem
    omega
  have hsucc_le : ℓ + 1 ≤ 2 * ℓ := by omega
  have hn_le_2 : n ≤ (2 ^ e * c) * ℓ ^ e := by
    calc
      n ≤ c * (ℓ + 1) ^ e := le_of_lt hn_lt_succ
      _ ≤ c * (2 * ℓ) ^ e := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hsucc_le e)
      _ = (2 ^ e * c) * ℓ ^ e := by rw [mul_pow]; ring
  have hdom : M * n ^ k < p ^ ℓ := by
    calc
      M * n ^ k ≤ M * ((2 ^ e * c) * ℓ ^ e) ^ k :=
        Nat.mul_le_mul_left M (Nat.pow_le_pow_left hn_le_2 k)
      _ = (M * (2 ^ e * c) ^ k) * ℓ ^ (e * k) := by rw [mul_pow, ← pow_mul]; ring
      _ < 2 ^ ℓ := ht₀ ℓ hℓ_ge_t₀
      _ ≤ p ^ ℓ := Nat.pow_le_pow_left hp ℓ
  exact ⟨ℓ, hℓ_pos, hℓ_le_n, hdom⟩

/-! ### Flagship Theorem A: `Parity_n ∉ AC⁰[p]` for EVERY Odd Prime `p` -/

/-- Exact sign-product identity for `parityFn n` over `ZMod p` (odd prime `p`):
`∏ i, (if x i then -1 else 1) = 1 - 2 * boolToZMod p (parityFn n x)`. -/
theorem zmod_sign_prod_eq_parity (p : ℕ) [Fact p.Prime] {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, if x i then (-1 : ZMod p) else 1) =
    1 - 2 * boolToZMod p (parityFn n x) := by
  have hprod : (∏ i : Fin n, if x i then (-1 : ZMod p) else 1) =
      (-1 : ZMod p) ^ (hammingWeight x) := by
    rw [hammingWeight, ← Finset.prod_filter (p := fun i : Fin n => x i = true)
      (f := fun _ => (-1 : ZMod p))]
    simp only [Finset.prod_const]
  rw [hprod, parityFn, modqFn]
  have hmod := Nat.div_add_mod (hammingWeight x) 2
  conv_lhs => rw [← hmod, pow_add, pow_mul]
  have hsq : ((-1 : ZMod p) ^ 2) = 1 := by ring
  rw [hsq, one_pow, one_mul]
  have hlt : hammingWeight x % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases h : hammingWeight x % 2
  · simp
  · simp; ring

/-- Core bridge: ANY degree-`≤ D` `ZMod p` polynomial approximating `parityFn n` on `U`
has disagreement set of size `≥ binomTail n D` (for every odd prime `p`). -/
theorem parity_poly_error_ge_binomTail (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) {n D : ℕ}
    (P : MvPolynomial (Fin n) (ZMod p)) (hdeg : P.totalDegree ≤ D) :
    binomTail n D ≤
    (Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x))).card := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    omega
  have h1ne : (1 : ZMod p) ≠ -1 := by
    intro h
    apply h2ne
    calc
      (2 : ZMod p) = 1 + 1 := by norm_num
      _ = 1 + (-1) := by nth_rw 2 [h]
      _ = 0 := by ring
  have hinv2 : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
  -- Coordinate change `x_i = 2⁻¹ * (1 - y_i)` (`y_i ∈ {1, -1}`), `Q(y) = 1 - 2 * P(2⁻¹ * (1 - y))`
  let subLin : Fin n → MvPolynomial (Fin n) (ZMod p) :=
    fun i => MvPolynomial.C (2 : ZMod p)⁻¹ * (1 - MvPolynomial.X i)
  let Q : MvPolynomial (Fin n) (ZMod p) := 1 - MvPolynomial.C 2 * MvPolynomial.bind₁ subLin P
  have hsub_deg : ∀ i : Fin n, (subLin i).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_one_sub_le _).trans (le_of_eq (MvPolynomial.totalDegree_X i))
  have hQ_deg : Q.totalDegree ≤ D := by
    refine (totalDegree_one_sub_le _).trans ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    calc
      (MvPolynomial.bind₁ subLin P).totalDegree ≤ 1 * P.totalDegree :=
        totalDegree_bind₁_le subLin 1 hsub_deg P
      _ = P.totalDegree := one_mul _
      _ ≤ D := hdeg
  let U : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x => P.eval (boolToZMod p ∘ x) = boolToZMod p (parityFn n x))
  have hagree : ∀ x ∈ U, Q.eval (fun i => if x i then (-1 : ZMod p) else 1) =
      ∏ i : Fin n, (if x i then (-1 : ZMod p) else 1) := by
    intro x hx
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hcomp : (fun i => (subLin i).eval (fun j => if x j then (-1 : ZMod p) else 1)) =
        boolToZMod p ∘ x := by
      funext i
      cases hxi : x i
      · simp [subLin, hxi]
      · simp only [subLin, hxi, ↓reduceIte, map_mul, map_sub, map_one, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Function.comp_apply, boolToZMod_true]
        have : (1 : ZMod p) - (-1) = 2 := by ring
        rw [this, hinv2]
    simp only [Q, map_sub, map_one, map_mul, MvPolynomial.eval_C]
    rw [eval_bind₁, hcomp, hx, zmod_sign_prod_eq_parity]
  have herr := smolensky_two_point_error_ge (1 : ZMod p) (-1 : ZMod p) h1ne one_ne_zero
    (neg_ne_zero.mpr one_ne_zero) U Q hQ_deg hagree
  have hdiff : Finset.univ \ U =
      Finset.univ.filter (fun x : Fin n → Bool =>
        P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x)) := by
    ext x; simp [U]
  rwa [hdiff] at herr

/-- **FLAGSHIP THEOREM A (Sharp Form — Razborov–Smolensky 1987 for `Parity_n`):**
For EVERY odd prime `p`, every `ℓ ≥ 1`, and every `C : AC0pCircuit p n` computing `parityFn n`:
whenever `16 * (2 * ((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ 9 * (n + 1)`, **`p ^ ℓ ≤ 8 * C.size`**. -/
theorem ac0p_parity_exponential_lower_bound_sharp (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (2 * ((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ 9 * (n + 1)) :
    p ^ ℓ ≤ 8 * C.size := by
  rcases exists_low_degree_poly_approx p ℓ hℓ C with ⟨P, hdeg, herr⟩
  have heq_filter : Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x)) =
      Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x)) := by
    ext x; simp [hcomp x]
  rw [heq_filter] at herr
  have hE_ge := parity_poly_error_ge_binomTail p hp_odd P hdeg
  have htail := binom_tail_ge_eighth_sharp n (((p - 1) * ℓ) ^ C.depth) hcond
  have hmul : 2 ^ n * p ^ ℓ ≤ (8 * C.size) * 2 ^ n := by
    calc
      2 ^ n * p ^ ℓ ≤ (8 * binomTail n (((p - 1) * ℓ) ^ C.depth)) * p ^ ℓ :=
        Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (((p - 1) * ℓ) ^ C.depth) * p ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin n → Bool =>
            P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x))).card * p ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 8 herr
      _ = (8 * C.size) * 2 ^ n := by ring
  have h2pos : 0 < 2 ^ n := by positivity
  rw [mul_comm (2 ^ n)] at hmul
  exact Nat.le_of_mul_le_mul_right hmul h2pos

/-- **FLAGSHIP THEOREM A (Clean Form):**
For EVERY odd prime `p`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit p n` computing `parityFn n`:
whenever `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n`, **`p ^ ℓ ≤ 8 * C.size`**
(giving exponential size `C.size ≥ p ^ Ω(n ^ (1 / (2 * d)))`). -/
theorem ac0p_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pCircuit p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by
  refine ac0p_parity_exponential_lower_bound_sharp p ℓ hp_odd hℓ C hcomp ?_
  let D := ((p - 1) * ℓ) ^ C.depth
  change 16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1)
  change 16 * D ^ 2 ≤ n at hcond
  rcases D with _ | D'
  · omega
  · have h3 : 2 * (D' + 1) + 1 ≤ 3 * (D' + 1) := by omega
    have hsq : (2 * (D' + 1) + 1) ^ 2 ≤ (3 * (D' + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
    nlinarith

/-- **FLAGSHIP THEOREM A (Arbitrary-Fan-Out DAG Version):**
Exact same exponential floor `p ^ ℓ ≤ 8 * C.size` for genuine arbitrary-fan-out `AC0pDAG p n`. -/
theorem ac0pDAG_parity_exponential_lower_bound (p ℓ : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2)
    (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n) (C : AC0pDAG p n)
    (hcomp : ∀ x : Fin n → Bool, C.eval x = parityFn n x)
    (hcond : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n) :
    p ^ ℓ ≤ 8 * C.size := by
  rcases C.exists_low_degree_poly_approx_on_subset p ℓ hℓ Finset.univ with ⟨P, hdeg, herr⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at herr
  have heq_filter : Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x)) =
      Finset.univ.filter (fun x : Fin n → Bool =>
      P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x)) := by
    ext x; simp [hcomp x]
  rw [heq_filter] at herr
  have hE_ge := parity_poly_error_ge_binomTail p hp_odd P hdeg
  have htail := binom_tail_ge_eighth n (((p - 1) * ℓ) ^ C.depth) hn hcond
  have hmul : p ^ ℓ * 2 ^ n ≤ (8 * C.size) * 2 ^ n := by
    calc
      p ^ ℓ * 2 ^ n = 2 ^ n * p ^ ℓ := mul_comm _ _
      _ ≤ (8 * binomTail n (((p - 1) * ℓ) ^ C.depth)) * p ^ ℓ := Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (((p - 1) * ℓ) ^ C.depth) * p ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin n → Bool =>
            P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (parityFn n x))).card * p ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ n) := Nat.mul_le_mul_left 8 herr
      _ = (8 * C.size) * 2 ^ n := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **`Parity_n ∉ AC⁰[p]` (Complexity-Class Separation for EVERY Odd Prime `p`):**
For EVERY odd prime `p`, constant depth `d`, and polynomial degree `k`, there exists `N₀` such that
for ALL `n ≥ N₀`, every depth-`≤ d` `AC0pCircuit p n` computing `Parity_n` has size `> n ^ k`. -/
theorem parity_not_in_ac0p (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit p n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = parityFn n x) → n ^ k < C.size := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : 1 ≤ p - 1 := by omega
  rcases d with _ | d'
  · -- Depth 0: degree `≤ 1`, so `16 * 1 ≤ n` works for EVERY `ℓ`!
    refine ⟨16, fun n hn C hdepth hcomp => ?_⟩
    have hd0 : C.depth = 0 := Nat.eq_zero_of_le_zero hdepth
    let ℓ := 8 * n ^ k + 1
    have hbound := ac0p_parity_exponential_lower_bound p ℓ hp_odd (by omega) (by omega) C hcomp
      (by simp [hd0]; omega)
    have hlt : 8 * n ^ k < p ^ ℓ :=
      lt_of_lt_of_le (by omega) ((Nat.lt_two_pow_self (n := ℓ)).le.trans
        (Nat.pow_le_pow_left hp2 ℓ))
    omega
  · let d := d' + 1
    let c := 16 * (p - 1) ^ (2 * d)
    have hc : 1 ≤ c := Nat.mul_pos (by norm_num) (Nat.pow_pos hp1_pos)
    rcases exists_large_param_for_poly_bound p c (2 * d) 8 k hp2 hc (by omega) with
      ⟨N₀, hN₀_pos, hN₀⟩
    refine ⟨N₀, fun n hn C hdepth hcomp => ?_⟩
    rcases hN₀ n hn with ⟨ℓ, hℓ_pos, hℓ_cond, hℓ_gt⟩
    have hbase : 1 ≤ (p - 1) * ℓ := Nat.mul_pos hp1_pos hℓ_pos
    have hcond_C : 16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n := by
      calc
        16 * (((p - 1) * ℓ) ^ C.depth) ^ 2
          ≤ 16 * (((p - 1) * ℓ) ^ d) ^ 2 :=
            Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hdepth) 2)
        _ = c * ℓ ^ (2 * d) := by
            dsimp only [c]
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]; ring
        _ ≤ n := hℓ_cond
    have hbound := ac0p_parity_exponential_lower_bound p ℓ hp_odd hℓ_pos (by omega) C hcomp hcond_C
    omega

/-! ### Concrete Machine-Checked Milestones for `Parity_n ∉ AC⁰[p]` -/

theorem parity_ac0_3_depth2_milestone (C : AC0pCircuit 3 2560000)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = parityFn 2560000 x) :
    7382 ≤ C.size := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : 1 ≤ (3 - 1) * 10 := by norm_num
  have hcond : 16 * (((3 - 1) * 10) ^ C.depth) ^ 2 ≤ 2560000 := by
    calc
      16 * (((3 - 1) * 10) ^ C.depth) ^ 2
        ≤ 16 * (((3 - 1) * 10) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 2560000 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 3 10 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

theorem parity_ac0_3_depth2_large_milestone (C : AC0pCircuit 3 40960000)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = parityFn 40960000 x) :
    435848051 ≤ C.size := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : 1 ≤ (3 - 1) * 20 := by norm_num
  have hcond : 16 * (((3 - 1) * 20) ^ C.depth) ^ 2 ≤ 40960000 := by
    calc
      16 * (((3 - 1) * 20) ^ C.depth) ^ 2
        ≤ 16 * (((3 - 1) * 20) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 40960000 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 3 20 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

theorem parity_ac0_3_depth3_milestone (C : AC0pCircuit 3 1024000000)
    (hd : C.depth ≤ 3) (hcomp : ∀ x, C.eval x = parityFn 1024000000 x) :
    7382 ≤ C.size := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : 1 ≤ (3 - 1) * 10 := by norm_num
  have hcond : 16 * (((3 - 1) * 10) ^ C.depth) ^ 2 ≤ 1024000000 := by
    calc
      16 * (((3 - 1) * 10) ^ C.depth) ^ 2
        ≤ 16 * (((3 - 1) * 10) ^ 3) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 1024000000 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 3 10 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

theorem parity_ac0_5_depth2_milestone (C : AC0pCircuit 5 16777216)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = parityFn 16777216 x) :
    48829 ≤ C.size := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hbase : 1 ≤ (5 - 1) * 8 := by norm_num
  have hcond : 16 * (((5 - 1) * 8) ^ C.depth) ^ 2 ≤ 16777216 := by
    calc
      16 * (((5 - 1) * 8) ^ C.depth) ^ 2
        ≤ 16 * (((5 - 1) * 8) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hbase hd) 2)
      _ = 16777216 := by norm_num
  have h := ac0p_parity_exponential_lower_bound 5 8 (by norm_num) (by norm_num) (by norm_num)
    C hcomp hcond
  norm_num at h
  omega

/-! ### Flagship Theorem B1: `MOD_3 ∉ AC⁰[2]` (Breaking `AC⁰[2]` WITH Unbounded `XOR` Gates!) -/

theorem hammingWeight_snoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    hammingWeight (Fin.snoc x b) = hammingWeight x + if b then 1 else 0 := by
  have hsum : ∀ {m : ℕ} (v : Fin m → Bool),
      hammingWeight v = ∑ i : Fin m, if v i then 1 else 0 := by
    intro m v
    rw [hammingWeight, Finset.card_filter]
  rw [hsum, hsum, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Exact `GF4` product recovery from the two `b = 0, 1` slices of `mod3Fn (n + 1)`:
`∏ i, (if x i then ω else 1) = ω + ω² * (1 + mod3(x, false)) + (1 + mod3(x, true))`. -/
theorem gf4_prod_eq_of_mod3_slices {n : ℕ} (x : Fin n → Bool) :
    (∏ i : Fin n, if x i then GF4.omega else 1) =
    GF4.omega +
      GF4.omega2 * (1 + GF4.zmod2ToGF4 (boolToZMod 2 (mod3Fn (n + 1) (Fin.snoc x false)))) +
      (1 + GF4.zmod2ToGF4 (boolToZMod 2 (mod3Fn (n + 1) (Fin.snoc x true)))) := by
  have hprod : (∏ i : Fin n, if x i then GF4.omega else 1) = GF4.omega ^ (hammingWeight x) := by
    rw [hammingWeight, ← Finset.prod_filter (p := fun i : Fin n => x i = true)
      (f := fun _ => GF4.omega)]
    simp only [Finset.prod_const]
  rw [hprod]
  simp_rw [mod3Fn, modqFn, hammingWeight_snoc]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hdiv := Nat.div_add_mod (hammingWeight x) 3
  conv_lhs => rw [← hdiv, pow_add, pow_mul, GF4.omega_cube, one_pow, one_mul]
  have hlt : hammingWeight x % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases h : hammingWeight x % 3
  · have h1 : (hammingWeight x + 1) % 3 = 1 := by omega
    rw [h1, pow_zero]
    decide
  · have h1 : (hammingWeight x + 1) % 3 = 2 := by omega
    rw [h1, pow_one]
    decide
  · have h1 : (hammingWeight x + 1) % 3 = 0 := by omega
    rw [h1, GF4.omega_sq]
    decide

/-- Core `GF4` degree-inapproximability lemma for `mod3Fn (n + 1)`: ANY `ZMod 2` polynomial
`P` of `totalDegree ≤ D` on `n + 1` bits disagrees with `mod3Fn (n + 1)` on at least `binomTail n D`
inputs! -/
theorem mod3_poly_error_ge_binomTail {n D : ℕ}
    (P : MvPolynomial (Fin (n + 1)) (ZMod 2)) (hdeg : P.totalDegree ≤ D) :
    binomTail n D ≤
    (Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))).card := by
  let PG : MvPolynomial (Fin (n + 1)) GF4 := MvPolynomial.map GF4.zmod2ToGF4 P
  have hPG_deg : PG.totalDegree ≤ D := (totalDegree_map_le _ _).trans hdeg
  let mkSub : MvPolynomial (Fin n) GF4 → Fin (n + 1) → MvPolynomial (Fin n) GF4 :=
    fun c i => Fin.lastCases (motive := fun _ => MvPolynomial (Fin n) GF4) c
      (fun j => MvPolynomial.C GF4.omega * (MvPolynomial.X j + 1)) i
  let sub0 : Fin (n + 1) → MvPolynomial (Fin n) GF4 := mkSub 0
  let sub1 : Fin (n + 1) → MvPolynomial (Fin n) GF4 := mkSub 1
  have hsub_deg : ∀ (c : MvPolynomial (Fin n) GF4), c.totalDegree ≤ 1 →
      ∀ i : Fin (n + 1), (mkSub c i).totalDegree ≤ 1 := by
    intro c hc i
    refine Fin.lastCases ?_ ?_ i
    · simpa [mkSub] using hc
    · intro j
      simp only [mkSub, Fin.lastCases_castSucc]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact le_of_eq (MvPolynomial.totalDegree_X j)
  let Q0 : MvPolynomial (Fin n) GF4 := 1 + MvPolynomial.bind₁ sub0 PG
  let Q2 : MvPolynomial (Fin n) GF4 := 1 + MvPolynomial.bind₁ sub1 PG
  let R : MvPolynomial (Fin n) GF4 :=
    MvPolynomial.C GF4.omega + MvPolynomial.C GF4.omega2 * Q0 + Q2
  have hQ0_deg : Q0.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    calc
      (MvPolynomial.bind₁ sub0 PG).totalDegree ≤ 1 * PG.totalDegree :=
        totalDegree_bind₁_le sub0 1 (hsub_deg 0 (by simp)) PG
      _ = PG.totalDegree := one_mul _
      _ ≤ D := hPG_deg
  have hQ2_deg : Q2.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    calc
      (MvPolynomial.bind₁ sub1 PG).totalDegree ≤ 1 * PG.totalDegree :=
        totalDegree_bind₁_le sub1 1 (hsub_deg 1 (by simp)) PG
      _ = PG.totalDegree := one_mul _
      _ ≤ D := hPG_deg
  have hR_deg : R.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hQ2_deg)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    exact hQ0_deg
  let E : Finset (Fin (n + 1) → Bool) :=
    Finset.univ.filter (fun x => P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))
  let U : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun x => Fin.snoc x false ∉ E ∧ Fin.snoc x true ∉ E)
  have hPG_eval : ∀ z : Fin (n + 1) → Bool,
      PG.eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (z i))) =
      GF4.zmod2ToGF4 (P.eval (boolToZMod 2 ∘ z)) := by
    intro z
    have hcomp : (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (z i))) =
        GF4.zmod2ToGF4 ∘ (boolToZMod 2 ∘ z) := rfl
    rw [hcomp, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
  have hlin_val : ∀ b : Bool,
      GF4.omega * ((if b then GF4.omega else (1 : GF4)) + 1) =
      GF4.zmod2ToGF4 (boolToZMod 2 b) := by
    intro b; cases b <;> decide
  have hagree : ∀ x ∈ U, R.eval (fun i => if x i then GF4.omega else 1) =
      ∏ i : Fin n, (if x i then GF4.omega else 1) := by
    intro x hx
    simp only [U, E, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    rcases hx with ⟨h0, h1⟩
    have hcomp0 : (fun i => (sub0 i).eval (fun j => if x j then GF4.omega else 1)) =
        (fun i => GF4.zmod2ToGF4 (boolToZMod 2 ((Fin.snoc x false : Fin (n + 1) → Bool) i))) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [sub0, mkSub]
      · intro j
        simp only [sub0, mkSub, Fin.lastCases_castSucc, map_mul, map_add,
          map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [Fin.snoc_castSucc (α := fun _ => Bool)]
        exact hlin_val (x j)
    have hcomp1 : (fun i => (sub1 i).eval (fun j => if x j then GF4.omega else 1)) =
        (fun i => GF4.zmod2ToGF4 (boolToZMod 2 ((Fin.snoc x true : Fin (n + 1) → Bool) i))) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [sub1, mkSub]
      · intro j
        simp only [sub1, mkSub, Fin.lastCases_castSucc, map_mul, map_add,
          map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [Fin.snoc_castSucc (α := fun _ => Bool)]
        exact hlin_val (x j)
    simp only [R, Q0, Q2, map_add, map_mul, map_one, MvPolynomial.eval_C, eval_bind₁,
      hcomp0, hcomp1, hPG_eval, h0, h1]
    exact (gf4_prod_eq_of_mod3_slices x).symm
  have herr_U := smolensky_two_point_error_ge (1 : GF4) GF4.omega GF4.omega_ne_one.symm
    GF4.one_ne_zero' GF4.omega_ne_zero U R hR_deg hagree
  -- Every `x ∈ Finset.univ \ U` maps injectively into `E` via `snoc x false` (if in `E`) else `snoc x true`!
  have hcard_le : (Finset.univ \ U).card ≤ E.card := by
    let f : (Fin n → Bool) → (Fin (n + 1) → Bool) :=
      fun x => if Fin.snoc x false ∈ E then Fin.snoc x false else Fin.snoc x true
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and, U,
        Finset.mem_filter, not_and_or, not_not] at hx
      dsimp only [f]
      by_cases h0 : Fin.snoc x false ∈ E
      · simp [h0]
      · simp [h0]
        exact hx.resolve_left h0
    · intro x₁ _ x₂ _ heq
      funext i
      have hi := congrArg (fun g => g i.castSucc) heq
      dsimp only [f] at hi
      split_ifs at hi <;> simpa only [Fin.snoc_castSucc] using hi
  exact herr_U.trans hcard_le

/-- **FLAGSHIP THEOREM B1 (`MOD_3 ∉ AC⁰[2]` — Sharp Exponential Bound on `n + 1` Unweighted Bits):**
For every `ℓ ≥ 1`, `n ≥ 1`, and `C : AC0pCircuit 2 (n + 1)` computing `mod3Fn (n + 1)`:
whenever `16 * (ℓ ^ C.depth) ^ 2 ≤ n`, **`2 ^ ℓ ≤ 16 * C.size`** (`size ≥ 2 ^ Ω(n ^ (1 / (2d)))`). -/
theorem ac0_2_mod3_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pCircuit 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3Fn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * C.size := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases exists_low_degree_poly_approx 2 ℓ hℓ C with ⟨P, hdeg, herr⟩
  simp only [show 2 - 1 = 1 from rfl, one_mul] at hdeg
  have hfeq : Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (C.eval x)) =
      Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x)) := by
    ext x; simp [hcomp x]
  rw [hfeq] at herr
  have hE_ge := mod3_poly_error_ge_binomTail P hdeg
  have htail := binom_tail_ge_eighth n (ℓ ^ C.depth) hn hcond
  have hmul : 2 ^ ℓ * 2 ^ n ≤ (16 * C.size) * 2 ^ n := by
    calc
      2 ^ ℓ * 2 ^ n = 2 ^ n * 2 ^ ℓ := mul_comm _ _
      _ ≤ (8 * binomTail n (ℓ ^ C.depth)) * 2 ^ ℓ := Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (ℓ ^ C.depth) * 2 ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))).card * 2 ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ (n + 1)) := Nat.mul_le_mul_left 8 herr
      _ = (16 * C.size) * 2 ^ n := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- Complementary `mod3ZeroFn` (`3 ∣ weight x`) version of `ac0_2_mod3_exponential_lower_bound`. -/
theorem ac0_2_mod3Zero_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pCircuit 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3ZeroFn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (C.size + 1) := by
  have hnot : ∀ x : Fin (n + 1) → Bool, (AC0pCircuit.not C).eval x = mod3Fn (n + 1) x := by
    intro x
    simp only [AC0pCircuit.eval_not, hcomp x, mod3ZeroFn, mod3Fn, modqFn]
    cases h : decide (hammingWeight x % 3 = 0) <;> simp_all
  exact ac0_2_mod3_exponential_lower_bound ℓ hℓ hn (AC0pCircuit.not C) hnot hcond

/-- **Arbitrary-Fan-Out DAG Version of `MOD_3 ∉ AC⁰[2]`:**
`2 ^ ℓ ≤ 16 * C.size` for every genuine arbitrary-fan-out `AC0pDAG 2 (n + 1)` computing `mod3Fn`. -/
theorem ac0_2_DAG_mod3_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ} (hn : 1 ≤ n)
    (C : AC0pDAG 2 (n + 1)) (hcomp : ∀ x : Fin (n + 1) → Bool, C.eval x = mod3Fn (n + 1) x)
    (hcond : 16 * (ℓ ^ C.depth) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * C.size := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases C.exists_low_degree_poly_approx_on_subset 2 ℓ hℓ Finset.univ with ⟨P, hdeg, herr⟩
  simp only [show 2 - 1 = 1 from rfl, one_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hdeg herr
  have hfeq : Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (C.eval x)) =
      Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
      P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x)) := by
    ext x; simp [hcomp x]
  rw [hfeq] at herr
  have hE_ge := mod3_poly_error_ge_binomTail P hdeg
  have htail := binom_tail_ge_eighth n (ℓ ^ C.depth) hn hcond
  have hmul : 2 ^ ℓ * 2 ^ n ≤ (16 * C.size) * 2 ^ n := by
    calc
      2 ^ ℓ * 2 ^ n = 2 ^ n * 2 ^ ℓ := mul_comm _ _
      _ ≤ (8 * binomTail n (ℓ ^ C.depth)) * 2 ^ ℓ := Nat.mul_le_mul_right _ htail
      _ = 8 * (binomTail n (ℓ ^ C.depth) * 2 ^ ℓ) := by ring
      _ ≤ 8 * ((Finset.univ.filter (fun x : Fin (n + 1) → Bool =>
            P.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (mod3Fn (n + 1) x))).card * 2 ^ ℓ) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hE_ge)
      _ ≤ 8 * (C.size * 2 ^ (n + 1)) := Nat.mul_le_mul_left 8 herr
      _ = (16 * C.size) * 2 ^ n := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! ### Flagship Theorem B1 (Three-Point `{1, ω, ω²}^m` GF4 + Paley–Zygmund Form) -/

/-- Weighted `MOD_3` on `2m` bits `(a_i, b_i)`: `true` iff `(∑ (a_i + 2 b_i)) % 3 ≠ 0`. -/
def mod3WeightedFn (m : ℕ) (x : Fin (2 * m) → Bool) : Bool :=
  decide ((∑ i : Fin m,
    ((if x ⟨2 * i.val, by omega⟩ then 1 else 0) +
      2 * (if x ⟨2 * i.val + 1, by omega⟩ then 1 else 0))) % 3 ≠ 0)

/-- Injects `{1, ω, ω²}^m` (indexed by `Fin m → Fin 3`) into `{0, 1}^{2m}`:
`0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`. -/
def encodeRoot3 (m : ℕ) (a : Fin m → Fin 3) : Fin (2 * m) → Bool :=
  fun k =>
    let i : Fin m := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then decide ((a i).val = 1) else decide ((a i).val = 2)

theorem encodeRoot3_injective (m : ℕ) : Function.Injective (encodeRoot3 m) := by
  intro a₁ a₂ h
  funext i
  have h0 := congrArg (fun f => f ⟨2 * i.val, by omega⟩) h
  have h1 := congrArg (fun f => f ⟨2 * i.val + 1, by omega⟩) h
  simp only [encodeRoot3, show (2 * i.val) / 2 = i.val by omega,
    show (2 * i.val) % 2 = 0 by omega, ↓reduceIte,
    show (2 * i.val + 1) / 2 = i.val by omega,
    show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero] at h0 h1
  have ha₁ : (a₁ i).val < 3 := (a₁ i).isLt
  have ha₂ : (a₂ i).val < 3 := (a₂ i).isLt
  apply Fin.ext
  interval_cases h₁ : (a₁ i).val <;> interval_cases h₂ : (a₂ i).val <;> simp_all

theorem mod3WeightedFn_encodeRoot3 (m : ℕ) (a : Fin m → Fin 3) :
    mod3WeightedFn m (encodeRoot3 m a) =
    decide (∏ i : Fin m, GF4.root3 (a i) ≠ 1) := by
  have hsum : (∑ i : Fin m,
      ((if encodeRoot3 m a ⟨2 * i.val, by omega⟩ then 1 else 0) +
        2 * (if encodeRoot3 m a ⟨2 * i.val + 1, by omega⟩ then 1 else 0))) =
      ∑ i : Fin m, (a i).val := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [encodeRoot3, show (2 * i.val) / 2 = i.val by omega,
      show (2 * i.val) % 2 = 0 by omega, ↓reduceIte,
      show (2 * i.val + 1) / 2 = i.val by omega,
      show (2 * i.val + 1) % 2 = 1 by omega, one_ne_zero]
    have hlt := (a i).isLt
    interval_cases h : (a i).val <;> simp
  have hprod : (∏ i : Fin m, GF4.root3 (a i)) = GF4.omega ^ (∑ i : Fin m, (a i).val) := by
    simp_rw [GF4.root3_eq_omega_pow, Finset.prod_pow_eq_pow_sum]
  rw [mod3WeightedFn, hsum, hprod]
  have hdiv := Nat.div_add_mod (∑ i : Fin m, (a i).val) 3
  conv_rhs => rw [← hdiv, pow_add, pow_mul, GF4.omega_cube, one_pow, one_mul]
  have hlt : (∑ i : Fin m, (a i).val) % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases h : (∑ i : Fin m, (a i).val) % 3
  · simp
  · simp [GF4.omega_ne_one]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, decide_true, GF4.omega_sq]
    decide

/-- **FLAGSHIP THEOREM B1 (Three-Point `{1, ω, ω²}^m` GF4 Cyclic-Shift + Paley–Zygmund Bound):**
Directly approximates `C : AC0pCircuit 2 (2 * m)` on the `3^m`-point encoded torus `{1, ω, ω²}^m`
(`E.card * 2^ℓ ≤ C.size * 3^m`), applies `smolensky_gf4_three_point_error_ge` (`d₀ + d₁ + d₂ = 3m`)
and `trinomial_tail_ge_sixteenth` (exact 2nd & 4th moment Paley–Zygmund), yielding
**`2 ^ ℓ ≤ 48 * C.size`** whenever `1 ≤ m`, `1 ≤ ℓ`, and `24 * (ℓ ^ C.depth) ^ 2 ≤ m`! -/
theorem ac0_2_mod3_three_point_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {m : ℕ} (hm : 1 ≤ m)
    (C : AC0pCircuit 2 (2 * m))
    (hcomp : ∀ x : Fin (2 * m) → Bool, C.eval x = mod3WeightedFn m x)
    (hcond : 24 * (ℓ ^ C.depth) ^ 2 ≤ m) :
    2 ^ ℓ ≤ 48 * C.size := by
  let T : Finset (Fin (2 * m) → Bool) := Finset.univ.image (encodeRoot3 m)
  have hT_card : T.card = 3 ^ m := by
    rw [Finset.card_image_of_injective _ (encodeRoot3_injective m), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rcases exists_low_degree_gf4_poly_approx_on_subset ℓ hℓ C T with ⟨P, hP_deg, hP_err⟩
  rw [hT_card] at hP_err
  -- Pull `P` back to `z ∈ {1, ω, ω²}^m` via degree-2 Lagrange indicators `bitA(z), bitB(z)`
  let subBits : Fin (2 * m) → MvPolynomial (Fin m) GF4 := fun k =>
    let i : Fin m := ⟨k.val / 2, by omega⟩
    if k.val % 2 = 0 then
      1 + MvPolynomial.C GF4.omega2 * MvPolynomial.X i +
        MvPolynomial.C GF4.omega * MvPolynomial.X i ^ 2
    else
      1 + MvPolynomial.C GF4.omega * MvPolynomial.X i +
        MvPolynomial.C GF4.omega2 * MvPolynomial.X i ^ 2
  have hsub_deg : ∀ k : Fin (2 * m), (subBits k).totalDegree ≤ 2 := by
    intro k
    dsimp only [subBits]
    split_ifs <;>
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp only [MvPolynomial.totalDegree_C, zero_add]
        calc
          ((MvPolynomial.X _ : MvPolynomial (Fin m) GF4) ^ 2).totalDegree
            ≤ 2 * (MvPolynomial.X _ : MvPolynomial (Fin m) GF4).totalDegree :=
              MvPolynomial.totalDegree_pow _ _
          _ = 2 := by simp [MvPolynomial.totalDegree_X]
  let Q : MvPolynomial (Fin m) GF4 := 1 + MvPolynomial.bind₁ subBits P
  let D := 2 * ℓ ^ C.depth
  have hQ_deg : Q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_bind₁_le subBits 2 hsub_deg P).trans (Nat.mul_le_mul_left 2 hP_deg)
  -- Coordinate-0 linear shifts `shift1 (z) = (ω * z_0, z_1, ...)` and `shift2 (z) = (ω² * z_0, z_1, ...)`
  let i0 : Fin m := ⟨0, hm⟩
  let sh1 : Fin m → MvPolynomial (Fin m) GF4 :=
    fun i => if i = i0 then MvPolynomial.C GF4.omega * MvPolynomial.X i else MvPolynomial.X i
  let sh2 : Fin m → MvPolynomial (Fin m) GF4 :=
    fun i => if i = i0 then MvPolynomial.C GF4.omega2 * MvPolynomial.X i else MvPolynomial.X i
  have hsh_deg : ∀ (c : GF4) (i : Fin m),
      (if i = i0 then MvPolynomial.C c * MvPolynomial.X i else MvPolynomial.X i).totalDegree ≤ 1 := by
    intro c i
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_X]
    · exact le_of_eq (MvPolynomial.totalDegree_X i)
  let Q1 : MvPolynomial (Fin m) GF4 := MvPolynomial.bind₁ sh1 Q
  let Q2 : MvPolynomial (Fin m) GF4 := MvPolynomial.bind₁ sh2 Q
  have hQ1_deg : Q1.totalDegree ≤ D := by
    calc
      Q1.totalDegree ≤ 1 * Q.totalDegree := totalDegree_bind₁_le sh1 1 (hsh_deg GF4.omega) Q
      _ = Q.totalDegree := one_mul _
      _ ≤ D := hQ_deg
  have hQ2_deg : Q2.totalDegree ≤ D := by
    calc
      Q2.totalDegree ≤ 1 * Q.totalDegree := totalDegree_bind₁_le sh2 1 (hsh_deg GF4.omega2) Q
      _ = Q.totalDegree := one_mul _
      _ ≤ D := hQ_deg
  let P₁ : MvPolynomial (Fin m) GF4 :=
    Q + MvPolynomial.C GF4.omega * Q2 + MvPolynomial.C GF4.omega2 * Q1
  let P₂ : MvPolynomial (Fin m) GF4 :=
    Q + MvPolynomial.C GF4.omega2 * Q2 + MvPolynomial.C GF4.omega * Q1
  have hP₁_deg : P₁.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hQ_deg ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ2_deg
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ1_deg
  have hP₂_deg : P₂.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le hQ_deg ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ2_deg
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; exact hQ1_deg
  -- Coordinate-0 bijections on `Fin m → Fin 3`
  let rot1 : (Fin m → Fin 3) → (Fin m → Fin 3) :=
    fun a i => if i = i0 then ⟨((a i).val + 1) % 3, Nat.mod_lt _ (by omega)⟩ else a i
  let rot2 : (Fin m → Fin 3) → (Fin m → Fin 3) :=
    fun a i => if i = i0 then ⟨((a i).val + 2) % 3, Nat.mod_lt _ (by omega)⟩ else a i
  have hrot1_eval : ∀ a : Fin m → Fin 3,
      (fun i => (sh1 i).eval (GF4.root3 ∘ a)) = GF4.root3 ∘ rot1 a := by
    intro a; funext i
    dsimp only [sh1, rot1, Function.comp_apply]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      have h3 : ∀ v : Fin 3, GF4.omega * GF4.root3 v =
          GF4.root3 ⟨(v.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ := by
        intro v; fin_cases v <;> rfl
      exact h3 (a i)
    · simp
  have hrot2_eval : ∀ a : Fin m → Fin 3,
      (fun i => (sh2 i).eval (GF4.root3 ∘ a)) = GF4.root3 ∘ rot2 a := by
    intro a; funext i
    dsimp only [sh2, rot2, Function.comp_apply]
    split_ifs
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply]
      have h3 : ∀ v : Fin 3, GF4.omega2 * GF4.root3 v =
          GF4.root3 ⟨(v.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
        intro v; fin_cases v <;> rfl
      exact h3 (a i)
    · simp
  have hrot1_prod : ∀ a : Fin m → Fin 3,
      (∏ i : Fin m, GF4.root3 (rot1 a i)) = GF4.omega * ∏ i : Fin m, GF4.root3 (a i) := by
    intro a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ (fun i => GF4.root3 (a i)) (Finset.mem_univ i0)]
    have herase : ∏ i ∈ Finset.univ.erase i0, GF4.root3 (rot1 a i) =
        ∏ i ∈ Finset.univ.erase i0, GF4.root3 (a i) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [rot1, Finset.ne_of_mem_erase hi]
    rw [herase, ← mul_assoc]
    congr 1
    simp only [rot1, ↓reduceIte]
    have h3 : ∀ v : Fin 3, GF4.root3 ⟨(v.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ =
        GF4.omega * GF4.root3 v := by
      intro v; fin_cases v <;> rfl
    exact h3 (a i0)
  have hrot2_prod : ∀ a : Fin m → Fin 3,
      (∏ i : Fin m, GF4.root3 (rot2 a i)) = GF4.omega2 * ∏ i : Fin m, GF4.root3 (a i) := by
    intro a
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ (fun i => GF4.root3 (a i)) (Finset.mem_univ i0)]
    have herase : ∏ i ∈ Finset.univ.erase i0, GF4.root3 (rot2 a i) =
        ∏ i ∈ Finset.univ.erase i0, GF4.root3 (a i) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      simp [rot2, Finset.ne_of_mem_erase hi]
    rw [herase, ← mul_assoc]
    congr 1
    simp only [rot2, ↓reduceIte]
    have h3 : ∀ v : Fin 3, GF4.root3 ⟨(v.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ =
        GF4.omega2 * GF4.root3 v := by
      intro v; fin_cases v <;> rfl
    exact h3 (a i0)
  have hsub_eval : ∀ a : Fin m → Fin 3,
      (fun k => (subBits k).eval (GF4.root3 ∘ a)) =
      (fun k => GF4.zmod2ToGF4 (boolToZMod 2 (encodeRoot3 m a k))) := by
    intro a; funext k
    dsimp only [subBits, encodeRoot3]
    split_ifs
    · simp only [map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_apply]
      have h3 : ∀ v : Fin 3,
          1 + GF4.omega2 * GF4.root3 v + GF4.omega * (GF4.root3 v) ^ 2 =
          GF4.zmod2ToGF4 (boolToZMod 2 (decide (v.val = 1))) := by
        intro v; fin_cases v <;> rw [sq] <;> decide
      exact h3 (a ⟨k.val / 2, by omega⟩)
    · simp only [map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Function.comp_apply]
      have h3 : ∀ v : Fin 3,
          1 + GF4.omega * GF4.root3 v + GF4.omega2 * (GF4.root3 v) ^ 2 =
          GF4.zmod2ToGF4 (boolToZMod 2 (decide (v.val = 2))) := by
        intro v; fin_cases v <;> rw [sq] <;> decide
      exact h3 (a ⟨k.val / 2, by omega⟩)
  let E : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun a => Q.eval (GF4.root3 ∘ a) ≠
      if ∏ i : Fin m, GF4.root3 (a i) = 1 then 1 else 0)
  have hQ_ok : ∀ a : Fin m → Fin 3, a ∉ E →
      Q.eval (GF4.root3 ∘ a) = if ∏ i : Fin m, GF4.root3 (a i) = 1 then 1 else 0 := by
    intro a ha
    simpa [E] using ha
  have hE_card_eq : E.card =
      (T.filter (fun x =>
        P.eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) ≠
        GF4.zmod2ToGF4 (boolToZMod 2 (C.eval x)))).card := by
    refine Finset.card_bij (fun a _ => encodeRoot3 m a) ?_ ?_ ?_
    · intro a ha
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_filter, T, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨⟨a, rfl⟩, ?_⟩
      intro heq
      apply ha
      simp only [Q, map_add, map_one, eval_bind₁, hsub_eval, heq, hcomp,
        mod3WeightedFn_encodeRoot3]
      by_cases h1 : ∏ i : Fin m, GF4.root3 (a i) = 1
      · simp only [h1, ne_eq, not_true_eq_false, decide_false, boolToZMod_false, map_zero,
          ↓reduceIte, add_zero]
      · simp only [h1, ne_eq, not_false_eq_true, decide_true, boolToZMod_true, map_one, ↓reduceIte]
        rfl
    · intro a₁ _ a₂ _ h; exact encodeRoot3_injective m h
    · intro x hx
      simp only [Finset.mem_filter, T, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨⟨a, rfl⟩, hne⟩
      refine ⟨a, ?_, rfl⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      intro heq
      apply hne
      simp only [Q, map_add, map_one, eval_bind₁, hsub_eval] at heq
      rw [hcomp, mod3WeightedFn_encodeRoot3]
      have hadd1 : ∀ u v : GF4, 1 + u = v → u = 1 + v := by
        intro u v h; cases u <;> cases v <;> first | rfl | (exfalso; revert h; decide)
      have hu := hadd1 _ _ heq
      rw [hu]
      by_cases h1 : ∏ i : Fin m, GF4.root3 (a i) = 1
      · simp only [h1, ne_eq, not_true_eq_false, decide_false, boolToZMod_false, map_zero,
          ↓reduceIte]
        rfl
      · simp only [h1, ne_eq, not_false_eq_true, decide_true, boolToZMod_true, map_one, ↓reduceIte,
          add_zero]
  let U : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun a => a ∉ E ∧ rot1 a ∉ E ∧ rot2 a ∉ E)
  have hagree₁ : ∀ a ∈ U, P₁.eval (GF4.root3 ∘ a) = ∏ i : Fin m, GF4.root3 (a i) := by
    intro a ha
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨h0, h1, h2⟩
    simp only [P₁, Q1, Q2, map_add, map_mul, MvPolynomial.eval_C, eval_bind₁,
      hrot1_eval, hrot2_eval, hQ_ok a h0, hQ_ok (rot1 a) h1, hQ_ok (rot2 a) h2,
      hrot1_prod, hrot2_prod]
    have hnz : ∏ i : Fin m, GF4.root3 (a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => GF4.root3_ne_zero _)
    have hkey : ∀ z : GF4, z ≠ 0 →
        (if z = 1 then (1 : GF4) else 0) +
        GF4.omega * (if GF4.omega2 * z = 1 then 1 else 0) +
        GF4.omega2 * (if GF4.omega * z = 1 then 1 else 0) = z := by decide
    exact hkey _ hnz
  have hagree₂ : ∀ a ∈ U, P₂.eval (GF4.root3 ∘ a) = (∏ i : Fin m, GF4.root3 (a i)) ^ 2 := by
    intro a ha
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨h0, h1, h2⟩
    simp only [P₂, Q1, Q2, map_add, map_mul, MvPolynomial.eval_C, eval_bind₁,
      hrot1_eval, hrot2_eval, hQ_ok a h0, hQ_ok (rot1 a) h1, hQ_ok (rot2 a) h2,
      hrot1_prod, hrot2_prod]
    have hnz : ∏ i : Fin m, GF4.root3 (a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => GF4.root3_ne_zero _)
    have hkey : ∀ z : GF4, z ≠ 0 →
        (if z = 1 then (1 : GF4) else 0) +
        GF4.omega2 * (if GF4.omega2 * z = 1 then 1 else 0) +
        GF4.omega * (if GF4.omega * z = 1 then 1 else 0) = z ^ 2 := by
      intro z hz; cases z with
      | zero => exact absurd rfl hz
      | one => rw [sq]; decide
      | omega => rw [sq]; decide
      | omega2 => rw [sq]; decide
    exact hkey _ hnz
  have hrot1_inj : Function.Injective rot1 := by
    intro a₁ a₂ h; funext i
    have hi := congrArg (fun f => f i) h
    dsimp only [rot1] at hi
    split_ifs at hi
    · have h1 := congrArg Fin.val hi; dsimp only at h1
      have := (a₁ i).isLt; have := (a₂ i).isLt; exact Fin.ext (by omega)
    · exact hi
  have hrot2_inj : Function.Injective rot2 := by
    intro a₁ a₂ h; funext i
    have hi := congrArg (fun f => f i) h
    dsimp only [rot2] at hi
    split_ifs at hi
    · have h1 := congrArg Fin.val hi; dsimp only at h1
      have := (a₁ i).isLt; have := (a₂ i).isLt; exact Fin.ext (by omega)
    · exact hi
  have hcompl_le : (Finset.univ \ U).card ≤ 3 * E.card := by
    let E1 := Finset.univ.filter (fun a => rot1 a ∈ E)
    let E2 := Finset.univ.filter (fun a => rot2 a ∈ E)
    have hsub : Finset.univ \ U ⊆ E ∪ (E1 ∪ E2) := by
      intro a ha
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, U, Finset.mem_filter, not_and_or,
        not_not] at ha
      simp only [Finset.mem_union, E1, E2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha
    have hE1 : E1.card ≤ E.card := by
      refine Finset.card_le_card_of_injOn rot1 ?_ (fun _ _ _ _ h => hrot1_inj h)
      intro a ha; simp only [E1, Finset.mem_coe, Finset.mem_filter] at ha ⊢; exact ha.2
    have hE2 : E2.card ≤ E.card := by
      refine Finset.card_le_card_of_injOn rot2 ?_ (fun _ _ _ _ h => hrot2_inj h)
      intro a ha; simp only [E2, Finset.mem_coe, Finset.mem_filter] at ha ⊢; exact ha.2
    calc
      (Finset.univ \ U).card ≤ (E ∪ (E1 ∪ E2)).card := Finset.card_le_card hsub
      _ ≤ E.card + (E1 ∪ E2).card := Finset.card_union_le _ _
      _ ≤ E.card + (E1.card + E2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ E.card + (E.card + E.card) := Nat.add_le_add_left (Nat.add_le_add hE1 hE2) _
      _ = 3 * E.card := by ring
  have hsmol := smolensky_gf4_three_point_error_ge U P₁ P₂ hP₁_deg hP₂_deg hagree₁ hagree₂
  have h6D : 6 * D ^ 2 ≤ m := by
    dsimp only [D]; nlinarith
  have htail := trinomial_tail_ge_sixteenth m D hm h6D
  have hmul : 2 ^ ℓ * 3 ^ m ≤ (48 * C.size) * 3 ^ m := by
    calc
      2 ^ ℓ * 3 ^ m = 3 ^ m * 2 ^ ℓ := mul_comm _ _
      _ ≤ (16 * (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ htail
      _ ≤ (16 * (Finset.univ \ U).card) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hsmol)
      _ ≤ (16 * (3 * E.card)) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hcompl_le)
      _ = 48 * (E.card * 2 ^ ℓ) := by ring
      _ ≤ 48 * (C.size * 3 ^ m) := by rw [hE_card_eq]; exact Nat.mul_le_mul_left 48 hP_err
      _ = (48 * C.size) * 3 ^ m := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **`MOD_3 ∉ AC⁰[2]` (Complexity-Class Separation):**
For every constant depth `d` and polynomial degree `k`, there exists `N₀` such that for all
`n ≥ N₀`, every depth-`≤ d` `AC0pCircuit 2 n` computing `MOD_3` has size `> n ^ k`. -/
theorem mod3_not_in_ac0_2 (d k : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ C : AC0pCircuit 2 n, C.depth ≤ d →
      (∀ x : Fin n → Bool, C.eval x = mod3Fn n x) → n ^ k < C.size := by
  rcases d with _ | d'
  · refine ⟨17, fun n hn C hdepth hcomp => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd0 : C.depth = 0 := Nat.eq_zero_of_le_zero hdepth
    let ℓ := 16 * (m + 1) ^ k + 1
    have hbound := ac0_2_mod3_exponential_lower_bound ℓ (by omega) (by omega) C hcomp
      (by simp [hd0]; omega)
    have hlt : 16 * (m + 1) ^ k < 2 ^ ℓ :=
      lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := ℓ)).le
    omega
  · let d := d' + 1
    rcases exists_large_param_for_poly_bound 2 16 (2 * d) (16 * 2 ^ k) k (by norm_num)
        (by norm_num) (by omega) with ⟨N₀, hN₀_pos, hN₀⟩
    refine ⟨N₀ + 1, fun n hn C hdepth hcomp => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm_ge : N₀ ≤ m := by omega
    have hm_pos : 1 ≤ m := le_trans hN₀_pos hm_ge
    rcases hN₀ m hm_ge with ⟨ℓ, hℓ_pos, hℓ_cond, hℓ_gt⟩
    have hcond_C : 16 * (ℓ ^ C.depth) ^ 2 ≤ m := by
      calc
        16 * (ℓ ^ C.depth) ^ 2 ≤ 16 * (ℓ ^ d) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hℓ_pos hdepth) 2)
        _ = 16 * ℓ ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
        _ ≤ m := hℓ_cond
    have hbound := ac0_2_mod3_exponential_lower_bound ℓ hℓ_pos hm_pos C hcomp hcond_C
    have hm1_le : (m + 1) ^ k ≤ 2 ^ k * m ^ k := by
      calc
        (m + 1) ^ k ≤ (2 * m) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ k * m ^ k := mul_pow 2 m k
    have hlt : 16 * (m + 1) ^ k < 2 ^ ℓ := by
      calc
        16 * (m + 1) ^ k ≤ 16 * (2 ^ k * m ^ k) := Nat.mul_le_mul_left 16 hm1_le
        _ = (16 * 2 ^ k) * m ^ k := by ring
        _ < 2 ^ ℓ := hℓ_gt
    omega

/-! ### Concrete Machine-Checked Milestones for `MOD_3 ∉ AC⁰[2]` -/

theorem mod3_ac0_2_depth2_milestone (C : AC0pCircuit 2 2560001)
    (hd : C.depth ≤ 2) (hcomp : ∀ x, C.eval x = mod3Fn 2560001 x) :
    65536 ≤ C.size := by
  have hcond : 16 * (20 ^ C.depth) ^ 2 ≤ 2560000 := by
    calc
      16 * (20 ^ C.depth) ^ 2 ≤ 16 * (20 ^ 2) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hd) 2)
      _ = 2560000 := by norm_num
  have h := ac0_2_mod3_exponential_lower_bound 20 (by norm_num) (by norm_num) C hcomp hcond
  norm_num at h
  omega

theorem mod3_ac0_2_depth3_milestone (C : AC0pCircuit 2 268435457)
    (hd : C.depth ≤ 3) (hcomp : ∀ x, C.eval x = mod3Fn 268435457 x) :
    4096 ≤ C.size := by
  have hcond : 16 * (16 ^ C.depth) ^ 2 ≤ 268435456 := by
    calc
      16 * (16 ^ C.depth) ^ 2 ≤ 16 * (16 ^ 3) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hd) 2)
      _ = 268435456 := by norm_num
  have h := ac0_2_mod3_exponential_lower_bound 16 (by norm_num) (by norm_num) C hcomp hcond
  norm_num at h
  omega

/-! ### Flagship Theorem B2: `MAJ_n ∉ AC⁰[2]` via Constant-Depth `MOD_3 ≤ MAJ` Reduction -/

/-- Exact constant-restriction reduction `TH_t ≤ MAJ_m`: for `2 * N ≤ m` and `1 ≤ t ≤ N + 1`,
padding `x : Fin N → Bool` with `m / 2 + 1 - t` constants `true` and remaining `false`
realizes `threshFn N t x` as a restriction of `majFn m` (preserving depth `≤` and size `≤`). -/
def threshFromMajRestrict (m N t : ℕ) : Fin m → Fin N ⊕ Bool :=
  fun i =>
    if h : i.val < N then Sum.inl ⟨i.val, h⟩
    else Sum.inr (decide (i.val < N + (m / 2 + 1 - t)))

theorem applyRestrict_threshFromMaj_weight (m N t : ℕ) (hm : 2 * N ≤ m)
    (ht1 : 1 ≤ t) (_ht2 : t ≤ N + 1) (x : Fin N → Bool) :
    hammingWeight (AC0pCircuit.applyRestrict (threshFromMajRestrict m N t) x) =
    hammingWeight x + (m / 2 + 1 - t) := by
  let y := AC0pCircuit.applyRestrict (threshFromMajRestrict m N t) x
  have hpart : (Finset.univ.filter (fun i : Fin m => y i = true)).card =
      ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => i.val < N)).card +
      ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => ¬ (i.val < N))).card :=
    (Finset.card_filter_add_card_filter_not (fun i : Fin m => i.val < N)).symm
  have hleft : ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => i.val < N)).card =
      hammingWeight x := by
    refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin N)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [y, AC0pCircuit.applyRestrict, threshFromMajRestrict, hi.2] using hi.1
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, and_true]
      simpa [y, AC0pCircuit.applyRestrict, threshFromMajRestrict, j.isLt] using hj
  have hright : ((Finset.univ.filter (fun i : Fin m => y i = true)).filter (fun i => ¬ (i.val < N))).card =
      m / 2 + 1 - t := by
    rw [← Fintype.card_fin (m / 2 + 1 - t), ← Finset.card_univ]
    refine Finset.card_bij (fun i hi => (⟨i.val - N, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        have hlt : i.val < N + (m / 2 + 1 - t) := by
          have := hi.1
          simp only [y, AC0pCircuit.applyRestrict, threshFromMajRestrict,
            not_lt.mpr hi.2, ↓reduceDIte, decide_eq_true_eq] at this
          exact this
        omega⟩ : Fin (m / 2 + 1 - t))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi₁ hi₂
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨N + j.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      refine ⟨?_, by omega⟩
      have hge : ¬ (N + j.val < N) := by omega
      simp only [y, AC0pCircuit.applyRestrict, threshFromMajRestrict, hge, ↓reduceDIte,
        decide_eq_true_eq]
      exact Nat.add_lt_add_left j.isLt N
  rw [hammingWeight, hpart, hleft, hright]

theorem eval_restrict_threshFromMaj {q m N t : ℕ} (hm : 2 * N ≤ m)
    (ht1 : 1 ≤ t) (ht2 : t ≤ N + 1) (C : AC0pCircuit q m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y) (x : Fin N → Bool) :
    (C.restrict (threshFromMajRestrict m N t)).eval x = threshFn N t x := by
  rw [AC0pCircuit.eval_restrict, hcomp, majFn, threshFn,
    applyRestrict_threshFromMaj_weight m N t hm ht1 ht2 x]
  have hiff : m / 2 < hammingWeight x + (m / 2 + 1 - t) ↔ t ≤ hammingWeight x := by omega
  simp [hiff]

/-- Exact depth-`+2` `AC⁰` reduction `MOD_3 ≤ MAJ`:
builds `mod3Fn N` from `C : AC0pCircuit 2 m` (`m ≥ 2 * N`) computing `majFn m`, with
`depth ≤ C.depth + 2` and `size ≤ 2 + (N / 3 + 1) * (2 * C.size + 2)`. -/
def mod3FromMajCircuit (m N : ℕ) (C : AC0pCircuit 2 m) : AC0pCircuit 2 N :=
  let term : ℕ → AC0pCircuit 2 N := fun k =>
    let thLo := if k = 0 then AC0pCircuit.const true
                else C.restrict (threshFromMajRestrict m N (3 * k))
    let thHi := C.restrict (threshFromMajRestrict m N (3 * k + 1))
    AC0pCircuit.and [thLo, AC0pCircuit.not thHi]
  AC0pCircuit.not (AC0pCircuit.or ((List.range (N / 3 + 1)).map term))

theorem eval_mod3FromMajCircuit (m N : ℕ) (hm : 2 * N ≤ m) (C : AC0pCircuit 2 m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y) (x : Fin N → Bool) :
    (mod3FromMajCircuit m N C).eval x = mod3Fn N x := by
  simp only [mod3FromMajCircuit, AC0pCircuit.eval_not, AC0pCircuit.eval_or, List.any_map,
    Function.comp_def]
  have hiff : ((List.range (N / 3 + 1)).any (fun k =>
      (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
          else C.restrict (threshFromMajRestrict m N (3 * k)),
        AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x) = true) ↔
      hammingWeight x % 3 = 0 := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, hk, hterm⟩
      simp only [List.mem_range] at hk
      simp only [AC0pCircuit.eval_and, List.all_cons, List.all_nil, Bool.and_true,
        AC0pCircuit.eval_not, Bool.and_eq_true, Bool.not_eq_true'] at hterm
      have hhi : threshFn N (3 * k + 1) x = false := by
        rw [← eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
        exact hterm.2
      simp only [threshFn, decide_eq_false_iff_not, not_le] at hhi
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have hlo : threshFn N (3 * k) x = true := by
          rw [← eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
          simpa [hk0] using hterm.1
        simp only [threshFn, decide_eq_true_eq] at hlo
        omega
    · intro hdiv
      have hw_le : hammingWeight x ≤ N := by
        calc
          hammingWeight x ≤ Fintype.card (Fin N) := Finset.card_le_univ _
          _ = N := Fintype.card_fin N
      let k := hammingWeight x / 3
      have hk_range : k ∈ List.range (N / 3 + 1) := by
        simp only [List.mem_range]; omega
      have hw_eq : hammingWeight x = 3 * k := by omega
      refine ⟨k, hk_range, ?_⟩
      simp only [AC0pCircuit.eval_and, List.all_cons, List.all_nil, Bool.and_true,
        AC0pCircuit.eval_not, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceIte]
          rw [eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
          simp [threshFn, hw_eq]
      · rw [eval_restrict_threshFromMaj hm (by omega) (by omega) C hcomp x]
        simp only [threshFn, decide_eq_false_iff_not, not_le]
        omega
  simp only [mod3Fn, modqFn]
  by_cases h : hammingWeight x % 3 = 0
  · have htrue : ((List.range (N / 3 + 1)).any (fun k =>
        (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
            else C.restrict (threshFromMajRestrict m N (3 * k)),
          AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x)) = true :=
      hiff.mpr h
    rw [htrue]
    simp [h]
  · have hfalse : ((List.range (N / 3 + 1)).any (fun k =>
        (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
            else C.restrict (threshFromMajRestrict m N (3 * k)),
          AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x)) = false := by
      cases hv : (List.range (N / 3 + 1)).any (fun k =>
          (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
              else C.restrict (threshFromMajRestrict m N (3 * k)),
            AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).eval x) with
      | false => rfl
      | true => exact absurd (hiff.mp hv) h
    rw [hfalse]
    simp [h]

theorem depth_mod3FromMajCircuit_le (m N : ℕ) (C : AC0pCircuit 2 m) :
    (mod3FromMajCircuit m N C).depth ≤ C.depth + 2 := by
  simp only [mod3FromMajCircuit, AC0pCircuit.depth_not, AC0pCircuit.depth]
  have hlist : AC0pCircuit.depthList ((List.range (N / 3 + 1)).map (fun k =>
      AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
          else C.restrict (threshFromMajRestrict m N (3 * k)),
        AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))])) ≤ C.depth + 1 := by
    refine AC0pCircuit.depthList_le ?_
    intro c hc
    rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
    simp only [AC0pCircuit.depth, AC0pCircuit.depthList]
    have h1 : (if k = 0 then (AC0pCircuit.const (q := 2) (n := N) true)
        else C.restrict (threshFromMajRestrict m N (3 * k))).depth ≤ C.depth := by
      split_ifs
      · simp
      · exact AC0pCircuit.depth_restrict_le _ C
    have h2 : (C.restrict (threshFromMajRestrict m N (3 * k + 1))).depth ≤ C.depth :=
      AC0pCircuit.depth_restrict_le _ C
    omega
  omega

theorem size_mod3FromMajCircuit_le (m N : ℕ) (C : AC0pCircuit 2 m) :
    (mod3FromMajCircuit m N C).size ≤ 2 + (N / 3 + 1) * (2 * C.size + 2) := by
  simp only [mod3FromMajCircuit, AC0pCircuit.size_not, AC0pCircuit.size_or, List.map_map,
    Function.comp_def]
  have hsum : ((List.range (N / 3 + 1)).map (fun k =>
      (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
          else C.restrict (threshFromMajRestrict m N (3 * k)),
        AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).size)).sum ≤
      (N / 3 + 1) * (2 * C.size + 2) := by
    have hterm : ∀ k ∈ List.range (N / 3 + 1),
        (AC0pCircuit.and [if k = 0 then AC0pCircuit.const true
            else C.restrict (threshFromMajRestrict m N (3 * k)),
          AC0pCircuit.not (C.restrict (threshFromMajRestrict m N (3 * k + 1)))]).size ≤
        2 * C.size + 2 := by
      intro k _
      simp only [AC0pCircuit.size_and, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, AC0pCircuit.size_not]
      have h1 : (if k = 0 then (AC0pCircuit.const (q := 2) (n := N) true)
          else C.restrict (threshFromMajRestrict m N (3 * k))).size ≤ C.size := by
        split_ifs
        · simp
        · exact AC0pCircuit.size_restrict_le _ C
      have h2 : (C.restrict (threshFromMajRestrict m N (3 * k + 1))).size ≤ C.size :=
        AC0pCircuit.size_restrict_le _ C
      omega
    calc
      _ ≤ ((List.range (N / 3 + 1)).map (fun _ => 2 * C.size + 2)).sum :=
        List.sum_le_sum (fun k hk => hterm k hk)
      _ = (N / 3 + 1) * (2 * C.size + 2) := by simp
  omega

/-- **FLAGSHIP THEOREM B2 (`MAJ_m ∉ AC⁰[2]` — Quantitative Exponential Bound):**
For every `m ≥ 2 * (n + 1)`, `1 ≤ n`, `1 ≤ ℓ`, and `C : AC0pCircuit 2 m` computing `majFn m`:
whenever `16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n`,
**`2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2))`** (exponential size `2 ^ Ω(m ^ (1 / (2(d+2))))`). -/
theorem ac0_2_maj_exponential_lower_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {m n : ℕ}
    (hn : 1 ≤ n) (hm : 2 * (n + 1) ≤ m) (C : AC0pCircuit 2 m)
    (hcomp : ∀ y : Fin m → Bool, C.eval y = majFn m y)
    (hcond : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n) :
    2 ^ ℓ ≤ 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) := by
  let Cmod := mod3FromMajCircuit m (n + 1) C
  have hcomp_mod := eval_mod3FromMajCircuit m (n + 1) hm C hcomp
  have hdepth_mod := depth_mod3FromMajCircuit_le m (n + 1) C
  have hsize_mod := size_mod3FromMajCircuit_le m (n + 1) C
  have hcond_mod : 16 * (ℓ ^ Cmod.depth) ^ 2 ≤ n := by
    calc
      16 * (ℓ ^ Cmod.depth) ^ 2 ≤ 16 * (ℓ ^ (C.depth + 2)) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.pow_le_pow_right hℓ hdepth_mod) 2)
      _ ≤ n := hcond
  have hbound := ac0_2_mod3_exponential_lower_bound ℓ hℓ hn Cmod hcomp_mod hcond_mod
  exact hbound.trans (Nat.mul_le_mul_left 16 hsize_mod)

/-- **`MAJ ∉ AC⁰[2]` (Complexity-Class Separation):**
For every constant depth `d` and polynomial degree `k`, there exists `M₀` such that for ALL
`m ≥ M₀`, every depth-`≤ d` `AC0pCircuit 2 m` computing `majFn m` has size `> m ^ k`. -/
theorem maj_not_in_ac0_2 (d k : ℕ) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ C : AC0pCircuit 2 m, C.depth ≤ d →
      (∀ y : Fin m → Bool, C.eval y = majFn m y) → m ^ k < C.size := by
  let d' := d + 2
  rcases exists_large_param_for_poly_bound 2 16 (2 * d') (256 * 5 ^ k) (k + 1) (by norm_num)
      (by norm_num) (by omega) with ⟨N₀, hN₀_pos, hN₀⟩
  refine ⟨max 4 (2 * (N₀ + 1)), fun m hm C hdepth hcomp => ?_⟩
  let n := m / 2 - 1
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hn_ge : N₀ ≤ n := by
    have : 2 * (N₀ + 1) ≤ m := le_trans (le_max_right _ _) hm
    omega
  have hn_pos : 1 ≤ n := le_trans hN₀_pos hn_ge
  have hm_ge : 2 * (n + 1) ≤ m := by omega
  have hm_le : m ≤ 5 * n := by omega
  rcases hN₀ n hn_ge with ⟨ℓ, hℓ_pos, hℓ_cond, hℓ_gt⟩
  have hcond_C : 16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ n := by
    calc
      16 * (ℓ ^ (C.depth + 2)) ^ 2 ≤ 16 * (ℓ ^ d') ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
          (Nat.pow_le_pow_right hℓ_pos (by omega)) 2)
      _ = 16 * ℓ ^ (2 * d') := by rw [← pow_mul, mul_comm d' 2]
      _ ≤ n := hℓ_cond
  have hbound := ac0_2_maj_exponential_lower_bound ℓ hℓ_pos hn_pos hm_ge C hcomp hcond_C
  have hlin : 16 * (2 + ((n + 1) / 3 + 1) * (2 * C.size + 2)) ≤ 128 * n * (C.size + 1) := by
    have hdiv : (n + 1) / 3 + 1 ≤ 2 * n := by omega
    have h1 : ((n + 1) / 3 + 1) * (2 * C.size + 2) ≤ (2 * n) * (2 * C.size + 2) :=
      Nat.mul_le_mul_right _ hdiv
    nlinarith
  have hm_pow : m ^ k ≤ 5 ^ k * n ^ k := by
    calc
      m ^ k ≤ (5 * n) ^ k := Nat.pow_le_pow_left hm_le k
      _ = 5 ^ k * n ^ k := mul_pow 5 n k
  by_contra hle
  push Not at hle
  have hbad : 2 ^ ℓ ≤ 128 * n * (m ^ k + 1) :=
    hbound.trans (hlin.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle 1)))
  have hle_two : m ^ k + 1 ≤ 2 * (5 ^ k * n ^ k) := by
    have hpos : 1 ≤ 5 ^ k * n ^ k := Nat.mul_pos (by positivity) (Nat.pow_pos hn_pos)
    omega
  have hupper : 128 * n * (m ^ k + 1) ≤ (256 * 5 ^ k) * n ^ (k + 1) := by
    calc
      128 * n * (m ^ k + 1) ≤ 128 * n * (2 * (5 ^ k * n ^ k)) := Nat.mul_le_mul_left _ hle_two
      _ = (256 * 5 ^ k) * n ^ (k + 1) := by rw [pow_succ]; ring
  omega

end RazborovSmolenskyAC0p
