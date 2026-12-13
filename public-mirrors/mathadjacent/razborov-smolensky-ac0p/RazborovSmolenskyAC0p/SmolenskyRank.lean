module

public import RazborovSmolenskyAC0p.PolynomialApproximation

@[expose] public section

namespace RazborovSmolenskyAC0p

open scoped BigOperators

/-! ## Section 4: Pure-Integer Anti-Concentration (Zero Floats!) -/

/-! ### Part 4A: 5-Line Central Binomial Bound & Hypercube Tail Floor -/

/-- Exact integer central-binomial recurrence: `(k + 1) * C(2k + 2, k + 1) = 2 * (2k + 1) * C(2k, k)`. -/
theorem central_binom_step (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h2 := Nat.choose_succ_succ (2 * k + 1) k
  have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
    have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using this
  have h3 := Nat.add_one_mul_choose_eq (2 * k) k
  have h5 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
    have : Nat.choose (2 * k + 2) (k + 1) =
        Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := h2
    rw [this, hsym]; ring
  rw [h5]
  nlinarith

/-- **5-Line Exact Integer Central-Binomial Bound (Zero Stirling Floats!):**
For ALL `k : ℕ`, `(2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ 4 ^ (2 * k)`. -/
theorem central_binom_sq_le (k : ℕ) :
    (2 * k + 1) * (Nat.choose (2 * k) k) ^ 2 ≤ 4 ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := central_binom_step k
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    suffices hmul :
        (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) ≤
        (k + 1) ^ 2 * 4 ^ (2 * (k + 1)) from Nat.le_of_mul_le_mul_left hmul hpos
    have hlhs : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) =
        4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by
      have hsq : ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 =
          (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 := congrArg (· ^ 2) hstep
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k]
      calc
        (k + 1) ^ 2 * ((2 * k + 2 + 1) * (Nat.choose (2 * k + 2) (k + 1)) ^ 2)
          = (2 * k + 3) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 := by ring
        _ = (2 * k + 3) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 := by rw [hsq]
        _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by ring
    have hquad : (2 * k + 3) * (2 * k + 1) ≤ 4 * (k + 1) ^ 2 := by nlinarith
    have hpow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
    rw [hlhs, hpow]
    calc
      4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2)
        ≤ 4 * (2 * k + 3) * (2 * k + 1) * 4 ^ (2 * k) := Nat.mul_le_mul_left _ ih
      _ = 4 * ((2 * k + 3) * (2 * k + 1)) * 4 ^ (2 * k) := by ring
      _ ≤ 4 * (4 * (k + 1) ^ 2) * 4 ^ (2 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hquad)
      _ = (k + 1) ^ 2 * (16 * 4 ^ (2 * k)) := by ring

/-- Universal central-binomial bound for ALL `n : ℕ` (both even and odd):
`(n + 1) * (Nat.choose n (n / 2)) ^ 2 ≤ 2 ^ (2 * n)`. -/
theorem choose_middle_sq_le (n : ℕ) :
    (n + 1) * (Nat.choose n (n / 2)) ^ 2 ≤ 2 ^ (2 * n) := by
  have hpow4 : ∀ m : ℕ, 4 ^ m = 2 ^ (2 * m) := by
    intro m
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv, show k + k = 2 * k by omega, ← hpow4 (2 * k)]
    exact central_binom_sq_le k
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hdbl : 2 * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 2) (k + 1) := by
      have h2 := Nat.choose_succ_succ (2 * k + 1) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this
      rw [h2, hsym]; ring
    suffices h4 : 4 * ((2 * k + 1 + 1) * (Nat.choose (2 * k + 1) k) ^ 2) ≤
        4 * 2 ^ (2 * (2 * k + 1)) from Nat.le_of_mul_le_mul_left h4 (by norm_num)
    calc
      4 * ((2 * k + 1 + 1) * (Nat.choose (2 * k + 1) k) ^ 2)
        = (2 * k + 2) * (2 * Nat.choose (2 * k + 1) k) ^ 2 := by ring
      _ = (2 * k + 2) * (Nat.choose (2 * k + 2) (k + 1)) ^ 2 := by rw [hdbl]
      _ ≤ (2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 ^ (2 * (k + 1)) := central_binom_sq_le (k + 1)
      _ = 4 * 2 ^ (2 * (2 * k + 1)) := by
          rw [hpow4 (2 * (k + 1)), show 2 * (2 * (k + 1)) = 2 * (2 * k + 1) + 2 by omega,
            pow_add]; ring

/-- Hypercube upper tail sum `∑_{j > n / 2 + D} C(n, j)`. -/
def binomTail (n D : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => n / 2 + D < j), Nat.choose n j

/-- Exact integer hypercube tail floor: whenever `16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1)`,
at least `1 / 8` of `{0, 1}^n` has Hamming weight strictly above `n / 2 + D`. -/
theorem binom_tail_ge_eighth_sharp (n D : ℕ) (hcond : 16 * (2 * D + 1) ^ 2 ≤ 9 * (n + 1)) :
    2 ^ n ≤ 8 * binomTail n D := by
  let S := Finset.range (n + 1)
  let R := S.filter (fun j => n / 2 + D < j)
  let L' := S.filter (fun j => j + (n / 2 + D) < n)
  let M := S.filter (fun j => n ≤ j + (n / 2 + D) ∧ j ≤ n / 2 + D)
  have hsum_all : ∑ j ∈ S, Nat.choose n j = 2 ^ n := Nat.sum_range_choose n
  have hRL_eq : ∑ j ∈ L', Nat.choose n j = ∑ j ∈ R, Nat.choose n j := by
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [L', R, S, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [L', S, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      simp only [R, S, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨n - k, ?_, by omega⟩
      simp only [L', S, Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [L', S, Finset.mem_filter, Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega)).symm
  have hdisj_LR : Disjoint L' R := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [L', R, Finset.mem_filter] at h1 h2
    omega
  have hdisj_LRM : Disjoint (L' ∪ R) M := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_union, L', R, M, Finset.mem_filter] at h1 h2
    omega
  have hunion : (L' ∪ R) ∪ M = S := by
    ext j
    simp only [Finset.mem_union, L', R, M, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h1 : j + (n / 2 + D) < n
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases h2 : n / 2 + D < j
        · exact Or.inl (Or.inr ⟨h, h2⟩)
        · exact Or.inr ⟨h, by omega, by omega⟩
  have hpart : 2 ^ n = 2 * binomTail n D + ∑ j ∈ M, Nat.choose n j := by
    rw [← hsum_all, ← hunion, Finset.sum_union hdisj_LRM, Finset.sum_union hdisj_LR, hRL_eq]
    dsimp only [binomTail, R, S]
    ring
  have hM_card : M.card ≤ 2 * D + 1 := by
    have hsub : M ⊆ Finset.Icc (n - (n / 2 + D)) (n / 2 + D) := by
      intro j hj
      simp only [M, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    calc
      M.card ≤ (Finset.Icc (n - (n / 2 + D)) (n / 2 + D)).card := Finset.card_le_card hsub
      _ = n / 2 + D + 1 - (n - (n / 2 + D)) := Nat.card_Icc _ _
      _ ≤ 2 * D + 1 := by omega
  have hM_sum : ∑ j ∈ M, Nat.choose n j ≤ (2 * D + 1) * Nat.choose n (n / 2) := by
    calc
      ∑ j ∈ M, Nat.choose n j ≤ ∑ _j ∈ M, Nat.choose n (n / 2) :=
        Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j n)
      _ = M.card * Nat.choose n (n / 2) := by simp
      _ ≤ (2 * D + 1) * Nat.choose n (n / 2) := Nat.mul_le_mul_right _ hM_card
  have hM_le : 4 * (∑ j ∈ M, Nat.choose n j) ≤ 3 * 2 ^ n := by
    suffices hsq : (4 * ∑ j ∈ M, Nat.choose n j) ^ 2 ≤ (3 * 2 ^ n) ^ 2 from by
      nlinarith
    have hpos : 0 < n + 1 := Nat.succ_pos n
    suffices hmul : (n + 1) * (4 * ∑ j ∈ M, Nat.choose n j) ^ 2 ≤ (n + 1) * (3 * 2 ^ n) ^ 2 from
      Nat.le_of_mul_le_mul_left hmul hpos
    have hmid := choose_middle_sq_le n
    calc
      (n + 1) * (4 * ∑ j ∈ M, Nat.choose n j) ^ 2
        ≤ (n + 1) * (4 * ((2 * D + 1) * Nat.choose n (n / 2))) ^ 2 := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hM_sum) 2)
      _ = 16 * (2 * D + 1) ^ 2 * ((n + 1) * (Nat.choose n (n / 2)) ^ 2) := by ring
      _ ≤ (9 * (n + 1)) * 2 ^ (2 * n) := Nat.mul_le_mul hcond hmid
      _ = (n + 1) * (3 * 2 ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2]; ring
  omega

/-- Clean hypercube tail floor: for all `n ≥ 1` and `16 * D ^ 2 ≤ n`, `2 ^ n ≤ 8 * binomTail n D`. -/
theorem binom_tail_ge_eighth (n D : ℕ) (hn : 1 ≤ n) (hD : 16 * D ^ 2 ≤ n) :
    2 ^ n ≤ 8 * binomTail n D := by
  refine binom_tail_ge_eighth_sharp n D ?_
  rcases D with _ | D
  · omega
  · have h3 : 2 * (D + 1) + 1 ≤ 3 * (D + 1) := by omega
    have hsq : (2 * (D + 1) + 1) ^ 2 ≤ (3 * (D + 1)) ^ 2 := Nat.pow_le_pow_left h3 2
    nlinarith

/-! ### Part 4B: Exact 2nd & 4th Moment Paley–Zygmund Tail Floors (`{0, 1, 2}^m` and `{±1}^n`) -/

/-- Centered trinomial coordinate sum `∑_{i=1}^m (e_i - 1) ∈ ℤ` for `e : Fin m → Fin 3`. -/
def triCenteredSum (m : ℕ) (e : Fin m → Fin 3) : ℤ :=
  ∑ i : Fin m, (((e i).val : ℤ) - 1)

private theorem tri_single_moments :
    (∑ a : Fin 3, ((a.val : ℤ) - 1)) = 0 ∧
    (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 2) = 2 ∧
    (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 3) = 0 ∧
    (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 4) = 2 := by
  decide

private theorem sum_fin_succ_fin3 {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : (Fin (m + 1) → Fin 3) → α) :
    ∑ e : Fin (m + 1) → Fin 3, f e =
    ∑ a : Fin 3, ∑ e : Fin m → Fin 3, f (Fin.cons a e) := by
  let eEquiv : Fin 3 × (Fin m → Fin 3) ≃ (Fin (m + 1) → Fin 3) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, Fin.tail g)
      left_inv := fun ⟨a, e⟩ => by simp
      right_inv := fun g => Fin.cons_self_tail g }
  rw [← Fintype.sum_equiv eEquiv (fun p => f (eEquiv p)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type (fun p : Fin 3 × (Fin m → Fin 3) => f (Fin.cons p.1 p.2))

/-- Exact 1st, 2nd, 3rd, and 4th integer moments of `∑_{i=1}^m (e_i - 1)` on `{0, 1, 2}^m`. -/
theorem trinomial_exact_moments (m : ℕ) :
    (∑ e : Fin m → Fin 3, triCenteredSum m e) = 0 ∧
    3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) = (2 * (m : ℤ)) * 3 ^ m ∧
    (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 3) = 0 ∧
    3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) =
      (4 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) * 3 ^ m := by
  rcases tri_single_moments with ⟨h1, h2, h3, h4⟩
  induction m with
  | zero =>
    simp [triCenteredSum]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    have hcard : (∑ _e : Fin m → Fin 3, (1 : ℤ)) = 3 ^ m := by
      simp [Fintype.card_fin]
    have hstep_sum : ∀ (a : Fin 3) (e : Fin m → Fin 3),
        triCenteredSum (m + 1) (Fin.cons a e) = ((a.val : ℤ) - 1) + triCenteredSum m e := by
      intro a e
      simp [triCenteredSum, Fin.sum_univ_succ]; ring
    have hM1 : (∑ e : Fin (m + 1) → Fin 3, triCenteredSum (m + 1) e) = 0 := by
      rw [sum_fin_succ_fin3]
      have hinner : ∀ a : Fin 3,
          ∑ e : Fin m → Fin 3, triCenteredSum (m + 1) (Fin.cons a e) =
          ((a.val : ℤ) - 1) * (3 : ℤ) ^ m := by
        intro a
        simp_rw [hstep_sum]
        rw [Finset.sum_add_distrib, ih1, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast; rfl
      simp_rw [hinner]
      rw [← Finset.sum_mul, h1, zero_mul]
    have hM2 : 3 * (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 2) =
        (2 * ((m + 1 : ℕ) : ℤ)) * 3 ^ (m + 1) := by
      have hexp : ∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 2 =
          2 * (3 : ℤ) ^ m + 3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) := by
        rw [sum_fin_succ_fin3]
        have hpoly : ∀ (a : Fin 3) (e : Fin m → Fin 3),
            (triCenteredSum (m + 1) (Fin.cons a e)) ^ 2 =
            ((a.val : ℤ) - 1) ^ 2 * 1 + 2 * ((a.val : ℤ) - 1) * triCenteredSum m e +
            (triCenteredSum m e) ^ 2 := by
          intro a e; rw [hstep_sum]; ring
        have hinner : ∀ a : Fin 3,
            ∑ e : Fin m → Fin 3, (triCenteredSum (m + 1) (Fin.cons a e)) ^ 2 =
            ((a.val : ℤ) - 1) ^ 2 * 3 ^ m + ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2 := by
          intro a
          simp_rw [hpoly]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hcard, ih1, mul_zero, add_zero]
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        ring
      rw [hexp, mul_add, ih2]
      push_cast
      rw [pow_succ]
      ring
    have hM3 : (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 3) = 0 := by
      rw [sum_fin_succ_fin3]
      have hpoly : ∀ (a : Fin 3) (e : Fin m → Fin 3),
          (triCenteredSum (m + 1) (Fin.cons a e)) ^ 3 =
          ((a.val : ℤ) - 1) ^ 3 * 1 +
          3 * ((a.val : ℤ) - 1) ^ 2 * triCenteredSum m e +
          3 * ((a.val : ℤ) - 1) * (triCenteredSum m e) ^ 2 +
          (triCenteredSum m e) ^ 3 := by
        intro a e; rw [hstep_sum]; ring
      have hinner : ∀ a : Fin 3,
          ∑ e : Fin m → Fin 3, (triCenteredSum (m + 1) (Fin.cons a e)) ^ 3 =
          ((a.val : ℤ) - 1) ^ 3 * 3 ^ m +
          3 * ((a.val : ℤ) - 1) * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2 := by
        intro a
        simp_rw [hpoly]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcard, ih1, ih3, mul_zero,
          add_zero, add_zero]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, h3, zero_mul, zero_add,
        ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_zero, zero_mul]
    have hM4 : 3 * (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 4) =
        (4 * ((m + 1 : ℕ) : ℤ) ^ 2 - 2 * ((m + 1 : ℕ) : ℤ)) * 3 ^ (m + 1) := by
      have hexp : ∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 4 =
          2 * (3 : ℤ) ^ m +
          12 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) +
          3 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) := by
        rw [sum_fin_succ_fin3]
        have hpoly : ∀ (a : Fin 3) (e : Fin m → Fin 3),
            (triCenteredSum (m + 1) (Fin.cons a e)) ^ 4 =
            ((a.val : ℤ) - 1) ^ 4 * 1 +
            4 * ((a.val : ℤ) - 1) ^ 3 * triCenteredSum m e +
            6 * ((a.val : ℤ) - 1) ^ 2 * (triCenteredSum m e) ^ 2 +
            4 * ((a.val : ℤ) - 1) * (triCenteredSum m e) ^ 3 +
            (triCenteredSum m e) ^ 4 := by
          intro a e; rw [hstep_sum]; ring
        have hinner : ∀ a : Fin 3,
            ∑ e : Fin m → Fin 3, (triCenteredSum (m + 1) (Fin.cons a e)) ^ 4 =
            ((a.val : ℤ) - 1) ^ 4 * 3 ^ m +
            6 * ((a.val : ℤ) - 1) ^ 2 * (∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) +
            ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4 := by
          intro a
          simp_rw [hpoly]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, hcard, ih1, ih3, mul_zero, mul_zero, add_zero, add_zero]
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hA : (∑ a : Fin 3, ((a.val : ℤ) - 1) ^ 4 * 3 ^ m) = 2 * 3 ^ m := by
          rw [← Finset.sum_mul, h4]
        have hB : (∑ a : Fin 3, 6 * ((a.val : ℤ) - 1) ^ 2 *
            ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) =
            12 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, h2]; ring
        have hC : (∑ _a : Fin 3, ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) =
            3 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4 := by
          simp
        rw [hA, hB, hC]
      have hcalc : 3 * (∑ e : Fin (m + 1) → Fin 3, (triCenteredSum (m + 1) e) ^ 4) =
          6 * (3 : ℤ) ^ m +
          12 * (3 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 2) +
          3 * (3 * ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4) := by
        rw [hexp]; ring
      rw [hcalc, ih2, ih4]
      push_cast
      rw [pow_succ]
      ring
    exact ⟨hM1, hM2, hM3, hM4⟩

/-- **Exact Integer Paley–Zygmund Tail Floor on `{0, 1, 2}^m`:**
Whenever `1 ≤ m` and `6 * D ^ 2 ≤ m`, at least `3 / 32` (hence `≥ 1 / 16`) of all `e ∈ {0, 1, 2}^m`
satisfy `∑ i, (e i).val > m + D`. Zero floats, zero unimodality, zero Stirling! -/
theorem trinomial_paley_zygmund_tail (m D : ℕ) (hm : 1 ≤ m) (hD : 6 * D ^ 2 ≤ m) :
    3 * 3 ^ m ≤ 32 * (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card := by
  rcases trinomial_exact_moments m with ⟨_, hM2, _, hM4⟩
  let Z : (Fin m → Fin 3) → ℤ := fun e => (triCenteredSum m e) ^ 2
  let S1 : ℤ := ∑ e : Fin m → Fin 3, Z e
  let S2 : ℤ := ∑ e : Fin m → Fin 3, (Z e) ^ 2
  let A : Finset (Fin m → Fin 3) := Finset.univ.filter (fun e => (D : ℤ) ^ 2 < Z e)
  let Ac : Finset (Fin m → Fin 3) := Finset.univ.filter (fun e => ¬ ((D : ℤ) ^ 2 < Z e))
  have hS1_eq : 3 * S1 = 2 * (m : ℤ) * 3 ^ m := hM2
  have hS2_eq : 3 * S2 = (4 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) * 3 ^ m := by
    have h4 : S2 = ∑ e : Fin m → Fin 3, (triCenteredSum m e) ^ 4 := by
      refine Finset.sum_congr rfl (fun e _ => by simp [Z]; ring)
    rw [h4]; exact hM4
  have hS1_pos : (0 : ℤ) < S1 := by
    have h3pos : (0 : ℤ) < 3 ^ m := by positivity
    have hmpos : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  have hS2_bound : S2 * (3 : ℤ) ^ m ≤ 3 * S1 ^ 2 := by
    have h3m_nonneg : (0 : ℤ) ≤ 3 ^ m := by positivity
    have hm_nonneg : (0 : ℤ) ≤ m := by positivity
    have h1 : 3 * S2 ≤ 4 * (m : ℤ) ^ 2 * 3 ^ m := by nlinarith
    have h2 : 9 * (S2 * (3 : ℤ) ^ m) ≤ 9 * (3 * S1 ^ 2) := by
      calc
        9 * (S2 * (3 : ℤ) ^ m) = 3 * (3 * S2) * 3 ^ m := by ring
        _ ≤ 3 * (4 * (m : ℤ) ^ 2 * 3 ^ m) * 3 ^ m := by nlinarith
        _ = 3 * (2 * (m : ℤ) * 3 ^ m) ^ 2 := by ring
        _ = 3 * (3 * S1) ^ 2 := by rw [hS1_eq]
        _ = 9 * (3 * S1 ^ 2) := by ring
    linarith
  have hsplit : S1 = (∑ e ∈ A, Z e) + (∑ e ∈ Ac, Z e) := by
    simpa [S1, A, Ac] using (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : Fin m → Fin 3 => (D : ℤ) ^ 2 < Z e) Z).symm
  have hAc_le : ∑ e ∈ Ac, Z e ≤ (D : ℤ) ^ 2 * 3 ^ m := by
    calc
      ∑ e ∈ Ac, Z e ≤ ∑ _e ∈ Ac, (D : ℤ) ^ 2 := by
        refine Finset.sum_le_sum (fun e he => ?_)
        simp only [Ac, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at he
        exact he
      _ = (Ac.card : ℤ) * (D : ℤ) ^ 2 := by simp
      _ ≤ (3 ^ m : ℤ) * (D : ℤ) ^ 2 := by
        have hcard : Ac.card ≤ 3 ^ m := by
          calc
            Ac.card ≤ Fintype.card (Fin m → Fin 3) := Finset.card_le_univ _
            _ = 3 ^ m := by simp
        have hD2 : (0 : ℤ) ≤ (D : ℤ) ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD2
      _ = (D : ℤ) ^ 2 * 3 ^ m := by ring
  have hAc_quarter : 4 * (∑ e ∈ Ac, Z e) ≤ S1 := by
    have hDz : 6 * (D : ℤ) ^ 2 ≤ (m : ℤ) := by exact_mod_cast hD
    have h3m_nonneg : (0 : ℤ) ≤ 3 ^ m := by positivity
    nlinarith
  have hA_ge : 3 * S1 ≤ 4 * (∑ e ∈ A, Z e) := by linarith
  have hCS : (∑ e ∈ A, Z e) ^ 2 ≤ (A.card : ℤ) * (∑ e ∈ A, (Z e) ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have hAS2 : ∑ e ∈ A, (Z e) ^ 2 ≤ S2 := by
    refine Finset.sum_le_univ_sum_of_nonneg (fun e => by positivity)
  have hA_sq : 9 * S1 ^ 2 ≤ 16 * (A.card : ℤ) * S2 := by
    have hA_nonneg : (0 : ℤ) ≤ ∑ e ∈ A, Z e := Finset.sum_nonneg (fun e _ => by positivity)
    have hcard_nonneg : (0 : ℤ) ≤ (A.card : ℤ) := by positivity
    have h1 : (3 * S1) ^ 2 ≤ (4 * ∑ e ∈ A, Z e) ^ 2 := by nlinarith
    have h2 : (A.card : ℤ) * (∑ e ∈ A, (Z e) ^ 2) ≤ (A.card : ℤ) * S2 :=
      mul_le_mul_of_nonneg_left hAS2 hcard_nonneg
    nlinarith
  have hA_card : 3 * (3 : ℤ) ^ m ≤ 16 * (A.card : ℤ) := by
    have h3m_nonneg : (0 : ℤ) ≤ 3 ^ m := by positivity
    have hcard_nonneg : (0 : ℤ) ≤ (A.card : ℤ) := by positivity
    have hmul : 9 * S1 ^ 2 * (3 : ℤ) ^ m ≤ 48 * (A.card : ℤ) * S1 ^ 2 := by
      calc
        9 * S1 ^ 2 * (3 : ℤ) ^ m ≤ (16 * (A.card : ℤ) * S2) * (3 : ℤ) ^ m :=
          mul_le_mul_of_nonneg_right hA_sq h3m_nonneg
        _ = 16 * (A.card : ℤ) * (S2 * (3 : ℤ) ^ m) := by ring
        _ ≤ 16 * (A.card : ℤ) * (3 * S1 ^ 2) :=
          mul_le_mul_of_nonneg_left hS2_bound (by positivity)
        _ = 48 * (A.card : ℤ) * S1 ^ 2 := by ring
    have hS1sq_pos : (0 : ℤ) < S1 ^ 2 := by positivity
    nlinarith
  -- Symmetry `e ↦ 2 - e` partitions `A` into equal upper and lower tails!
  let TailHi : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun e => m + D < ∑ i, (e i).val)
  let TailLo : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun e => (∑ i, (e i).val) + D < m)
  have hcent_eq : ∀ e : Fin m → Fin 3,
      triCenteredSum m e = ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) := by
    intro e
    simp only [triCenteredSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]
  have hA_eq_union : A = TailHi ∪ TailLo := by
    ext e
    simp only [A, TailHi, TailLo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Z, hcent_eq]
    constructor
    · intro hgt
      by_cases h1 : m + D < ∑ i, (e i).val
      · exact Or.inl h1
      · right
        by_contra h2
        have hlo : -((D : ℤ)) ≤ ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) := by omega
        have hhi : ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) ≤ (D : ℤ) := by omega
        nlinarith
    · rintro (h1 | h2)
      · have : (D : ℤ) < ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) := by omega
        nlinarith
      · have : ((∑ i : Fin m, (e i).val : ℕ) : ℤ) - (m : ℤ) < -(D : ℤ) := by omega
        nlinarith
  have hdisj : Disjoint TailHi TailLo := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [TailHi, TailLo, Finset.mem_filter] at h1 h2
    omega
  have hsym : TailLo.card = TailHi.card := by
    let flip : (Fin m → Fin 3) → (Fin m → Fin 3) :=
      fun e i => ⟨2 - (e i).val, by omega⟩
    have hflip_sum : ∀ e : Fin m → Fin 3,
        (∑ i : Fin m, (flip e i).val) + (∑ i : Fin m, (e i).val) = 2 * m := by
      intro e
      rw [← Finset.sum_add_distrib]
      have h2 : ∀ i : Fin m, (flip e i).val + (e i).val = 2 := by
        intro i; dsimp [flip]; omega
      simp [h2, mul_comm]
    refine Finset.card_bij (fun e _ => flip e) ?_ ?_ ?_
    · intro e he
      simp only [TailLo, TailHi, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      have := hflip_sum e; omega
    · intro e₁ _ e₂ _ heq
      funext i
      have hi := congrArg (fun f => (f i).val) heq
      dsimp [flip] at hi
      exact Fin.ext (by omega)
    · intro e he
      simp only [TailHi, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨flip e, ?_, ?_⟩
      · simp only [TailLo, Finset.mem_filter, Finset.mem_univ, true_and]
        have := hflip_sum e; omega
      · funext i; exact Fin.ext (by dsimp [flip]; omega)
  have hA_two : A.card = 2 * TailHi.card := by
    rw [hA_eq_union, Finset.card_union_of_disjoint hdisj, hsym, two_mul]
  have hZ : (3 * 3 ^ m : ℤ) ≤ 32 * (TailHi.card : ℤ) := by
    have : (A.card : ℤ) = 2 * (TailHi.card : ℤ) := by exact_mod_cast hA_two
    linarith
  exact_mod_cast hZ

/-- Corollary: `3 ^ m ≤ 16 * #{e ∈ {0, 1, 2}^m | ∑ e_i > m + D}` whenever `1 ≤ m` and `6 * D ^ 2 ≤ m`. -/
theorem trinomial_tail_ge_sixteenth (m D : ℕ) (hm : 1 ≤ m) (hD : 6 * D ^ 2 ≤ m) :
    3 ^ m ≤ 16 * (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card := by
  have h := trinomial_paley_zygmund_tail m D hm hD
  omega

/-- Exact 2nd & 4th moment Paley–Zygmund tail floor on `{±1}^n` (`∑ X^2 = n * 2^n`,
`∑ X^4 = (3 n^2 - 2 n) * 2^n`), giving a second completely independent zero-float proof of
`3 * 2^n ≤ 32 * binomTail n D` under `16 * D ^ 2 ≤ n`. -/
def hyperCenteredSum (n : ℕ) (x : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, if x i then (1 : ℤ) else -1

private theorem sum_fin_succ_bool {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : (Fin (n + 1) → Bool) → α) :
    ∑ x : Fin (n + 1) → Bool, f x =
    ∑ b : Bool, ∑ x : Fin n → Bool, f (Fin.cons b x) := by
  let eEquiv : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun g => (g 0, Fin.tail g)
      left_inv := fun ⟨b, x⟩ => by simp
      right_inv := fun g => Fin.cons_self_tail g }
  rw [← Fintype.sum_equiv eEquiv (fun p => f (eEquiv p)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type (fun p : Bool × (Fin n → Bool) => f (Fin.cons p.1 p.2))

theorem hypercube_exact_moments (n : ℕ) :
    (∑ x : Fin n → Bool, hyperCenteredSum n x) = 0 ∧
    (∑ x : Fin n → Bool, (hyperCenteredSum n x) ^ 2) = (n : ℤ) * 2 ^ n ∧
    (∑ x : Fin n → Bool, (hyperCenteredSum n x) ^ 3) = 0 ∧
    (∑ x : Fin n → Bool, (hyperCenteredSum n x) ^ 4) =
      (3 * (n : ℤ) ^ 2 - 2 * (n : ℤ)) * 2 ^ n := by
  induction n with
  | zero => simp [hyperCenteredSum]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    have hcard : (∑ _x : Fin n → Bool, (1 : ℤ)) = 2 ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    have hstep : ∀ (b : Bool) (x : Fin n → Bool),
        hyperCenteredSum (n + 1) (Fin.cons b x) =
        (if b then (1 : ℤ) else -1) + hyperCenteredSum n x := by
      intro b x; simp [hyperCenteredSum, Fin.sum_univ_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sum_fin_succ_bool]
      have hinner : ∀ b : Bool,
          ∑ x : Fin n → Bool, hyperCenteredSum (n + 1) (Fin.cons b x) =
          (if b then (1 : ℤ) else -1) * (2 : ℤ) ^ n := by
        intro b
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ih1, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast; rfl
      simp_rw [hinner]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    · rw [sum_fin_succ_bool]
      simp_rw [hstep]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hcomb : ∀ x : Fin n → Bool,
          ((1 : ℤ) + hyperCenteredSum n x) ^ 2 + ((-1 : ℤ) + hyperCenteredSum n x) ^ 2 =
          2 * 1 + 2 * (hyperCenteredSum n x) ^ 2 := fun x => by ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, ih2]
      push_cast; rw [pow_succ]; ring
    · rw [sum_fin_succ_bool]
      simp_rw [hstep]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hcomb : ∀ x : Fin n → Bool,
          ((1 : ℤ) + hyperCenteredSum n x) ^ 3 + ((-1 : ℤ) + hyperCenteredSum n x) ^ 3 =
          6 * hyperCenteredSum n x + 2 * (hyperCenteredSum n x) ^ 3 := fun x => by ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, ih1, ih3]
      ring
    · rw [sum_fin_succ_bool]
      simp_rw [hstep]
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hcomb : ∀ x : Fin n → Bool,
          ((1 : ℤ) + hyperCenteredSum n x) ^ 4 + ((-1 : ℤ) + hyperCenteredSum n x) ^ 4 =
          2 * 1 + 12 * (hyperCenteredSum n x) ^ 2 + 2 * (hyperCenteredSum n x) ^ 4 := fun x => by ring
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, ih2, ih4]
      push_cast; rw [pow_succ]; ring

/-! ## Section 5: Smolensky Linear-Algebraic Degree Reductions -/

/-! ### Part 5A: Unified Two-Point Smolensky Rank Bound over ANY Field `K` -/

/-- Exact count of subsets of `Fin n` of size `≤ B` equals `∑_{j ≤ B} C(n, j)`. -/
theorem card_subsets_le_eq_sum_choose (n B : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).card =
    ∑ j ∈ Finset.range (B + 1), Nat.choose n j := by
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).card =
      ∑ j ∈ Finset.range (B + 1),
        ((Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).filter
          (fun S => S.card = j)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  rw [hpart]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_range] at hj
  have hfeq : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ B)).filter
      (fun S => S.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by omega, h⟩
  rw [hfeq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Complement of `∑_{j ≤ n/2 + D} C(n, j)` inside `2^n` equals `binomTail n D`. -/
theorem sum_choose_le_add_binomTail (n D : ℕ) :
    (∑ j ∈ Finset.range (n / 2 + D + 1), Nat.choose n j) + binomTail n D = 2 ^ n := by
  have hsum := Nat.sum_range_choose n
  have hsplit : ∑ j ∈ Finset.range (n + 1), Nat.choose n j =
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2 + D), Nat.choose n j) +
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j => ¬ (j ≤ n / 2 + D)), Nat.choose n j) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => j ≤ n / 2 + D)
      (fun j => Nat.choose n j)).symm
  have htail : (Finset.range (n + 1)).filter (fun j => ¬ (j ≤ n / 2 + D)) =
      (Finset.range (n + 1)).filter (fun j => n / 2 + D < j) := by
    ext j; simp only [Finset.mem_filter, not_le]
  have hlow : ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j ≤ n / 2 + D), Nat.choose n j =
      ∑ j ∈ Finset.range (n / 2 + D + 1), Nat.choose n j := by
    by_cases hle : n / 2 + D ≤ n
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · have hsub : (Finset.range (n + 1)).filter (fun j => j ≤ n / 2 + D) = Finset.range (n + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; omega
      rw [hsub]
      refine Finset.sum_subset (by intro j hj; simp only [Finset.mem_range] at hj ⊢; omega) ?_
      intro j hj hnot
      simp only [Finset.mem_range] at hj hnot
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [← hsum, hsplit, hlow, htail, binomTail]

/-- **Unified Two-Point Smolensky Linear-Algebra Rank Bound:**
Over ANY field `K` and ANY two distinct nonzero points `u₀, u₁ ∈ K`, if `Q : MvPolynomial (Fin n) K`
has `totalDegree ≤ D` and agrees with `∏_{i=1}^n φ(x)_i` (`φ(x)_i ∈ {u₀, u₁}`) on `U ⊆ {0, 1}^n`,
then EVERY function `U → K` is a linear combination of multilinear monomials of degree `≤ n / 2 + D`,
hence `U.card ≤ ∑_{j ≤ n / 2 + D} C(n, j)`. -/
theorem smolensky_two_point_card_le {K : Type*} [Field K] {n D : ℕ}
    (u₀ u₁ : K) (hne : u₀ ≠ u₁) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (U : Finset (Fin n → Bool)) (Q : MvPolynomial (Fin n) K)
    (hdeg : Q.totalDegree ≤ D)
    (hagree : ∀ x ∈ U, Q.eval (fun i => if x i then u₁ else u₀) =
      ∏ i : Fin n, (if x i then u₁ else u₀)) :
    U.card ≤ ∑ j ∈ Finset.range (n / 2 + D + 1), Nat.choose n j := by
  classical
  let φ : (Fin n → Bool) → (Fin n → K) := fun x i => if x i then u₁ else u₀
  let ev : MvPolynomial (Fin n) K →ₗ[K] ({x // x ∈ U} → K) :=
    { toFun := fun P x => P.eval (φ x.1)
      map_add' := fun P₁ P₂ => by funext x; simp
      map_smul' := fun c P => by funext x; simp }
  have hdiff : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiff' : u₀ - u₁ ≠ 0 := sub_ne_zero.mpr hne
  -- Step 1: Surjectivity of `ev` via Lagrange indicator polynomials
  have hev_surj : Function.Surjective ev := by
    intro f
    let L : (Fin n → Bool) → MvPolynomial (Fin n) K := fun a =>
      ∏ i : Fin n, if a i then
        MvPolynomial.C (u₁ - u₀)⁻¹ * (MvPolynomial.X i - MvPolynomial.C u₀)
      else
        MvPolynomial.C (u₀ - u₁)⁻¹ * (MvPolynomial.X i - MvPolynomial.C u₁)
    have hL_eval : ∀ a b : Fin n → Bool, (L a).eval (φ b) = if b = a then 1 else 0 := by
      intro a b
      simp only [L, map_prod]
      by_cases hab : b = a
      · subst hab
        simp only [↓reduceIte]
        refine Finset.prod_eq_one (fun i _ => ?_)
        cases hb : b i <;> simp [φ, hb, inv_mul_cancel₀ hdiff, inv_mul_cancel₀ hdiff']
      · simp only [hab, ↓reduceIte]
        have hex : ∃ i : Fin n, b i ≠ a i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        rcases hex with ⟨i, hi⟩
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases ha : a i <;> cases hb : b i <;> simp_all [φ]
    refine ⟨∑ a : {x // x ∈ U}, MvPolynomial.C (f a) * L a.1, ?_⟩
    funext x
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    simp_rw [hL_eval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hne_a
      have hne_val : (x : Fin n → Bool) ≠ (a : Fin n → Bool) := Subtype.coe_ne_coe.mpr hne_a.symm
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne_val), mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  -- Step 2: Two-point power linearization `y ^ k = a_k * y + b_k` on `{u₀, u₁}`
  let coeffA : ℕ → K := fun k => (u₁ ^ k - u₀ ^ k) * (u₁ - u₀)⁻¹
  let coeffB : ℕ → K := fun k => u₀ ^ k - coeffA k * u₀
  have hpow_lin : ∀ (k : ℕ) (b : Bool),
      (if b then u₁ else u₀) ^ k = coeffA k * (if b then u₁ else u₀) + coeffB k := by
    intro k b
    cases b
    · simp [coeffB]
    · simp only [↓reduceIte, coeffA, coeffB]
      have hcalc : (u₁ ^ k - u₀ ^ k) * (u₁ - u₀)⁻¹ * u₁ +
          (u₀ ^ k - (u₁ ^ k - u₀ ^ k) * (u₁ - u₀)⁻¹ * u₀) =
          u₀ ^ k + (u₁ ^ k - u₀ ^ k) * ((u₁ - u₀)⁻¹ * (u₁ - u₀)) := by ring
      rw [hcalc, inv_mul_cancel₀ hdiff, mul_one]; ring
  -- Step 3: Multilinearization of any polynomial of degree `≤ B` into span of multilinear monomials `|T| ≤ B`
  let spanMultilin : ℕ → Submodule K ({x // x ∈ U} → K) := fun B =>
    Submodule.span K (Set.range (fun S : {S : Finset (Fin n) // S.card ≤ B} =>
      ev (∏ i ∈ S.1, MvPolynomial.X i)))
  have hmultilin : ∀ (B : ℕ) (g : MvPolynomial (Fin n) K),
      g.totalDegree ≤ B → ev g ∈ spanMultilin B := by
    intro B g hg
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem _ (fun m hm => ?_)
    have hm_deg : m.sum (fun _ k => k) ≤ B := by
      refine le_trans ?_ hg
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hm
    have hm_card : m.support.card ≤ B := by
      refine le_trans ?_ hm_deg
      rw [Finsupp.sum]
      calc
        m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum (fun i hi => by
            have hne0 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
            omega)
    have hmon_eq : ev (MvPolynomial.monomial m (g.coeff m)) =
        ∑ T ∈ m.support.powerset,
          (g.coeff m * (∏ i ∈ T, coeffA (m i)) * (∏ i ∈ m.support \ T, coeffB (m i))) •
            ev (∏ i ∈ T, MvPolynomial.X i) := by
      funext x
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.eval_monomial, map_prod, MvPolynomial.eval_X, Finsupp.prod]
      have hprod : ∏ i ∈ m.support, (φ x.1 i) ^ (m i) =
          ∏ i ∈ m.support, (coeffA (m i) * φ x.1 i + coeffB (m i)) :=
        Finset.prod_congr rfl (fun i _ => hpow_lin (m i) (x.1 i))
      rw [hprod, Finset.prod_add, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      rw [Finset.prod_mul_distrib]
      ring
    rw [hmon_eq]
    refine Submodule.sum_mem _ (fun T hT => ?_)
    refine Submodule.smul_mem _ _ ?_
    have hT_card : T.card ≤ B :=
      (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans hm_card
    exact Submodule.subset_span ⟨⟨T, hT_card⟩, rfl⟩
  -- Step 4: Two-point inverse linearization `y⁻¹ = α * y + β` on `{u₀, u₁}` & Monomial Flip
  let W := spanMultilin (n / 2 + D)
  let α : K := (u₁⁻¹ - u₀⁻¹) * (u₁ - u₀)⁻¹
  let β : K := u₀⁻¹ - α * u₀
  have hinv_lin : ∀ b : Bool,
      (if b then u₁ else u₀)⁻¹ = α * (if b then u₁ else u₀) + β := by
    intro b
    cases b
    · simp [β]
    · simp only [↓reduceIte, α, β]
      have hcalc : (u₁⁻¹ - u₀⁻¹) * (u₁ - u₀)⁻¹ * u₁ +
          (u₀⁻¹ - (u₁⁻¹ - u₀⁻¹) * (u₁ - u₀)⁻¹ * u₀) =
          u₀⁻¹ + (u₁⁻¹ - u₀⁻¹) * ((u₁ - u₀)⁻¹ * (u₁ - u₀)) := by ring
      rw [hcalc, inv_mul_cancel₀ hdiff, mul_one]; ring
  have hmon_in_W : ∀ S : Finset (Fin n), ev (∏ i ∈ S, MvPolynomial.X i) ∈ W := by
    intro S
    by_cases hle : S.card ≤ n / 2
    · exact Submodule.subset_span ⟨⟨S, by omega⟩, rfl⟩
    · have hcompl_card : Sᶜ.card ≤ n / 2 := by
        have hsum := Finset.card_add_card_compl S
        rw [Fintype.card_fin] at hsum
        omega
      let g : MvPolynomial (Fin n) K :=
        Q * ∏ i ∈ Sᶜ, (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β)
      have hev_eq : ev (∏ i ∈ S, MvPolynomial.X i) = ev g := by
        funext x
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, g, map_mul, map_prod, map_add,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [hagree x.1 x.2]
        have hprod_inv : ∏ i ∈ Sᶜ, (α * φ x.1 i + β) = ∏ i ∈ Sᶜ, (φ x.1 i)⁻¹ :=
          Finset.prod_congr rfl (fun i _ => (hinv_lin (x.1 i)).symm)
        rw [hprod_inv]
        have hsplit := Finset.prod_mul_prod_compl S (fun i => φ x.1 i)
        rw [← hsplit, mul_assoc, ← Finset.prod_mul_distrib]
        have hones : ∏ i ∈ Sᶜ, (φ x.1 i * (φ x.1 i)⁻¹) = 1 := by
          refine Finset.prod_eq_one (fun i _ => ?_)
          have hnz : φ x.1 i ≠ 0 := by cases hx : x.1 i <;> simp [φ, hx, hu₀, hu₁]
          exact mul_inv_cancel₀ hnz
        rw [hones, mul_one]
      have hg_deg : g.totalDegree ≤ n / 2 + D := by
        have hlin_deg : ∀ i : Fin n,
            (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β).totalDegree ≤ 1 := by
          intro i
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp [MvPolynomial.totalDegree_X]
        calc
          g.totalDegree ≤ Q.totalDegree +
              (∏ i ∈ Sᶜ, (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ D + ∑ i ∈ Sᶜ, (MvPolynomial.C α * MvPolynomial.X i + MvPolynomial.C β).totalDegree :=
            Nat.add_le_add hdeg (MvPolynomial.totalDegree_finsetProd _ _)
          _ ≤ D + ∑ _i ∈ Sᶜ, 1 := Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hlin_deg i)) D
          _ = D + Sᶜ.card := by simp
          _ ≤ n / 2 + D := by omega
      rw [hev_eq]
      exact hmultilin (n / 2 + D) g hg_deg
  -- Step 5: `W = ⊤` and dimension count!
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rcases hev_surj f with ⟨P, rfl⟩
    have hP_in : ev P ∈ spanMultilin P.totalDegree := hmultilin P.totalDegree P le_rfl
    have hsub : spanMultilin P.totalDegree ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨S, _⟩, rfl⟩
      exact hmon_in_W S
    exact hsub hP_in
  have hrank : U.card = Module.finrank K W := by
    rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_coe]
  rw [hrank]
  have hle_card : Module.finrank K W ≤
      Fintype.card {S : Finset (Fin n) // S.card ≤ n / 2 + D} := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  refine hle_card.trans ?_
  have hcard_sub : Fintype.card {S : Finset (Fin n) // S.card ≤ n / 2 + D} =
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ n / 2 + D)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
            invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_filter.mp hS).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hcard_sub, card_subsets_le_eq_sum_choose]

/-- Error-set lower bound corollary of `smolensky_two_point_card_le`. -/
theorem smolensky_two_point_error_ge {K : Type*} [Field K] {n D : ℕ}
    (u₀ u₁ : K) (hne : u₀ ≠ u₁) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0)
    (U : Finset (Fin n → Bool)) (Q : MvPolynomial (Fin n) K)
    (hdeg : Q.totalDegree ≤ D)
    (hagree : ∀ x ∈ U, Q.eval (fun i => if x i then u₁ else u₀) =
      ∏ i : Fin n, (if x i then u₁ else u₀)) :
    binomTail n D ≤ (Finset.univ \ U).card := by
  have hU := smolensky_two_point_card_le u₀ u₁ hne hu₀ hu₁ U Q hdeg hagree
  have hcompl : U.card + (Finset.univ \ U).card = 2 ^ n := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hle : U.card ≤ 2 ^ n := by
      calc
        U.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    omega
  have hsum := sum_choose_le_add_binomTail n D
  omega

/-! ### Part 5B: Exact Three-Point `GF4` Cyclic-Shift Smolensky Rank Bound (`{1, ω, ω²}^m`) -/

/-- Cyclic shift `-1 mod 3` on `Fin 3` (`0 ↦ 2, 1 ↦ 0, 2 ↦ 1`). -/
def fin3Shift1 (a : Fin 3) : Fin 3 := ⟨(a.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift `-2 mod 3` on `Fin 3` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def fin3Shift2 (a : Fin 3) : Fin 3 := ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩

theorem fin3_three_shift_sum (a : Fin 3) :
    a.val + (fin3Shift1 a).val + (fin3Shift2 a).val = 3 := by
  fin_cases a <;> decide

theorem gf4_pow_shift1 {z : GF4} (hz : z ≠ 0) (a : Fin 3) :
    z ^ a.val = z * z ^ (fin3Shift1 a).val := by
  have h3 := GF4.cube_eq_one hz
  fin_cases a
  · simp [fin3Shift1]; rw [← pow_succ', h3]
  · simp [fin3Shift1]
  · simp [fin3Shift1, sq]

theorem gf4_pow_shift2 {z : GF4} (hz : z ≠ 0) (a : Fin 3) :
    z ^ a.val = z ^ 2 * z ^ (fin3Shift2 a).val := by
  have h3 := GF4.cube_eq_one hz
  fin_cases a
  · simp [fin3Shift2]; rw [← pow_succ, h3]
  · simp [fin3Shift2]
    calc
      z = z * 1 := (mul_one z).symm
      _ = z * z ^ 3 := by rw [h3]
      _ = z ^ 2 * z ^ 2 := by ring
  · simp [fin3Shift2]

/-- **One-Line Cyclic-Shift Degree Lemma:** For EVERY `e : Fin m → Fin 3`, the three cyclic shifts
have degree sum `3 * m`, hence at least one has total degree `≤ m`! -/
theorem three_shift_min_le (m : ℕ) (e : Fin m → Fin 3) :
    (∑ i : Fin m, (e i).val) ≤ m ∨
    (∑ i : Fin m, (fin3Shift1 (e i)).val) ≤ m ∨
    (∑ i : Fin m, (fin3Shift2 (e i)).val) ≤ m := by
  have hsum : (∑ i : Fin m, (e i).val) +
      (∑ i : Fin m, (fin3Shift1 (e i)).val) +
      (∑ i : Fin m, (fin3Shift2 (e i)).val) = 3 * m := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin m, (e i).val + (fin3Shift1 (e i)).val + (fin3Shift2 (e i)).val = 3 :=
      fun i => fin3_three_shift_sum (e i)
    simp [hpt, mul_comm]
  omega

/-- **Exact Three-Point `GF4` Smolensky Rank Bound on `{1, ω, ω²}^m`:**
If `P₁, P₂ : MvPolynomial (Fin m) GF4` of degree `≤ D` match `∏ z_i` and `(∏ z_i)^2` on
`U ⊆ {1, ω, ω²}^m`, then EVERY function `U → GF4` is spanned by degree-`≤ m + D` monomials
`∏ z_i^{e_i}` (`e_i ∈ {0, 1, 2}`), hence `U.card ≤ #{e ∈ {0, 1, 2}^m | ∑ e_i ≤ m + D}`. -/
theorem smolensky_gf4_three_point_card_le {m D : ℕ}
    (U : Finset (Fin m → Fin 3)) (P₁ P₂ : MvPolynomial (Fin m) GF4)
    (hdeg₁ : P₁.totalDegree ≤ D) (hdeg₂ : P₂.totalDegree ≤ D)
    (hagree₁ : ∀ a ∈ U, P₁.eval (GF4.root3 ∘ a) = ∏ i : Fin m, GF4.root3 (a i))
    (hagree₂ : ∀ a ∈ U, P₂.eval (GF4.root3 ∘ a) = (∏ i : Fin m, GF4.root3 (a i)) ^ 2) :
    U.card ≤ (Finset.univ.filter (fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)).card := by
  classical
  let ev : MvPolynomial (Fin m) GF4 →ₗ[GF4] ({a // a ∈ U} → GF4) :=
    { toFun := fun P a => P.eval (GF4.root3 ∘ a.1)
      map_add' := fun P₁ P₂ => by funext a; simp
      map_smul' := fun c P => by funext a; simp }
  -- Step 1: Surjectivity via the 1-line `GF4` indicator `1 + (c⁻¹ z) + (c⁻¹ z)²`
  have hev_surj : Function.Surjective ev := by
    intro f
    let L : (Fin m → Fin 3) → MvPolynomial (Fin m) GF4 := fun a =>
      ∏ i : Fin m, (1 + MvPolynomial.C (GF4.root3 (a i))⁻¹ * MvPolynomial.X i +
        (MvPolynomial.C (GF4.root3 (a i))⁻¹ * MvPolynomial.X i) ^ 2)
    have hL_eval : ∀ a b : Fin m → Fin 3, (L a).eval (GF4.root3 ∘ b) = if b = a then 1 else 0 := by
      intro a b
      simp only [L, map_prod, map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Function.comp_apply]
      have hfac : ∀ i : Fin m,
          1 + (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) +
            ((GF4.root3 (a i))⁻¹ * GF4.root3 (b i)) ^ 2 =
          if b i = a i then 1 else 0 := by
        intro i
        have hu : (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) ≠ 0 :=
          mul_ne_zero (inv_ne_zero (GF4.root3_ne_zero _)) (GF4.root3_ne_zero _)
        rw [GF4.indicator_eq hu]
        have hiff : (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) = 1 ↔ b i = a i := by
          constructor
          · intro h
            have : GF4.root3 (b i) = GF4.root3 (a i) := by
              calc
                GF4.root3 (b i) = GF4.root3 (a i) * ((GF4.root3 (a i))⁻¹ * GF4.root3 (b i)) := by
                  rw [← mul_assoc, mul_inv_cancel₀ (GF4.root3_ne_zero _), one_mul]
                _ = GF4.root3 (a i) := by rw [h, mul_one]
            exact GF4.root3_injective this
          · intro h; rw [h, inv_mul_cancel₀ (GF4.root3_ne_zero _)]
        by_cases h : b i = a i
        · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr h) hc),
            ite_eq_left_iff.mpr (fun hc => absurd h hc)]
        · have hne : (GF4.root3 (a i))⁻¹ * GF4.root3 (b i) ≠ 1 := fun h1 => h (hiff.mp h1)
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne),
            ite_eq_right_iff.mpr (fun hc => absurd hc h)]
      simp_rw [hfac]
      by_cases hab : b = a
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        have hex : ∃ i, b i ≠ a i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    refine ⟨∑ a : {a // a ∈ U}, MvPolynomial.C (f a) * L a.1, ?_⟩
    funext x
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sum, map_mul, MvPolynomial.eval_C]
    simp_rw [hL_eval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hne
      have hne_val : (x : Fin m → Fin 3) ≠ (a : Fin m → Fin 3) := Subtype.coe_ne_coe.mpr hne.symm
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne_val), mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  -- Step 2: Mod `z_i^3 = 1` exponent reduction (preserves/decreases total degree!)
  let spanRed : ℕ → Submodule GF4 ({a // a ∈ U} → GF4) := fun B =>
    Submodule.span GF4 (Set.range (fun e : {e : Fin m → Fin 3 // ∑ i, (e i).val ≤ B} =>
      ev (∏ i : Fin m, MvPolynomial.X i ^ (e.1 i).val)))
  have hreduce : ∀ (B : ℕ) (g : MvPolynomial (Fin m) GF4),
      g.totalDegree ≤ B → ev g ∈ spanRed B := by
    intro B g hg
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem _ (fun s hs => ?_)
    let e : Fin m → Fin 3 := fun i => ⟨s i % 3, Nat.mod_lt _ (by omega)⟩
    have he_deg : ∑ i : Fin m, (e i).val ≤ B := by
      have h1 : ∑ i : Fin m, (e i).val ≤ ∑ i : Fin m, s i :=
        Finset.sum_le_sum (fun i _ => Nat.mod_le (s i) 3)
      have h2 : ∑ i : Fin m, s i = s.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
          simpa [Finsupp.mem_support_iff] using hi)).symm
      have h3 : s.sum (fun _ k => k) ≤ g.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun t : Fin m →₀ ℕ => t.sum (fun _ k => k)) hs
      omega
    have hmon_eq : ev (MvPolynomial.monomial s (g.coeff s)) =
        (g.coeff s) • ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) := by
      funext a
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        MvPolynomial.eval_monomial, map_prod, map_pow, MvPolynomial.eval_X, Function.comp_apply,
        Finsupp.prod]
      congr 1
      have hfull : ∏ i ∈ s.support, GF4.root3 (a.1 i) ^ s i =
          ∏ i : Fin m, GF4.root3 (a.1 i) ^ s i := by
        refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        have h0 : s i = 0 := by simpa [Finsupp.mem_support_iff] using hi
        simp [h0]
      rw [hfull]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have h3 := GF4.root3_cube (a.1 i)
      have hdiv := Nat.div_add_mod (s i) 3
      conv_lhs => rw [← hdiv, pow_add, pow_mul, h3, one_pow, one_mul]
    rw [hmon_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, he_deg⟩, rfl⟩)
  -- Step 3: 3-way cyclic shift maps EVERY `e : Fin m → Fin 3` into `W = spanRed (m + D)`!
  let W := spanRed (m + D)
  have he_in_W : ∀ e : Fin m → Fin 3, ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) ∈ W := by
    intro e
    rcases three_shift_min_le m e with h0 | h1 | h2
    · exact Submodule.subset_span ⟨⟨e, by omega⟩, rfl⟩
    · let g := P₁ * ∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift1 (e i)).val
      have hev_eq : ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) = ev g := by
        funext a
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, g, map_mul, map_prod, map_pow,
          MvPolynomial.eval_X, Function.comp_apply]
        rw [hagree₁ a.1 a.2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => gf4_pow_shift1 (GF4.root3_ne_zero _) (e i))
      have hg_deg : g.totalDegree ≤ m + D := by
        calc
          g.totalDegree ≤ P₁.totalDegree +
              (∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift1 (e i)).val).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ D + ∑ i : Fin m, (MvPolynomial.X i ^ (fin3Shift1 (e i)).val).totalDegree :=
            Nat.add_le_add hdeg₁ (MvPolynomial.totalDegree_finsetProd _ _)
          _ ≤ D + ∑ i : Fin m, (fin3Shift1 (e i)).val := by
            refine Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => ?_)) D
            calc
              (MvPolynomial.X i ^ (fin3Shift1 (e i)).val).totalDegree
                ≤ (fin3Shift1 (e i)).val * (MvPolynomial.X i : MvPolynomial (Fin m) GF4).totalDegree :=
                  MvPolynomial.totalDegree_pow _ _
              _ = (fin3Shift1 (e i)).val := by simp [MvPolynomial.totalDegree_X]
          _ ≤ m + D := by omega
      rw [hev_eq]
      exact hreduce (m + D) g hg_deg
    · let g := P₂ * ∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift2 (e i)).val
      have hev_eq : ev (∏ i : Fin m, MvPolynomial.X i ^ (e i).val) = ev g := by
        funext a
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, g, map_mul, map_prod, map_pow,
          MvPolynomial.eval_X, Function.comp_apply]
        rw [hagree₂ a.1 a.2, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun i _ => gf4_pow_shift2 (GF4.root3_ne_zero _) (e i))
      have hg_deg : g.totalDegree ≤ m + D := by
        calc
          g.totalDegree ≤ P₂.totalDegree +
              (∏ i : Fin m, MvPolynomial.X i ^ (fin3Shift2 (e i)).val).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
          _ ≤ D + ∑ i : Fin m, (MvPolynomial.X i ^ (fin3Shift2 (e i)).val).totalDegree :=
            Nat.add_le_add hdeg₂ (MvPolynomial.totalDegree_finsetProd _ _)
          _ ≤ D + ∑ i : Fin m, (fin3Shift2 (e i)).val := by
            refine Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => ?_)) D
            calc
              (MvPolynomial.X i ^ (fin3Shift2 (e i)).val).totalDegree
                ≤ (fin3Shift2 (e i)).val * (MvPolynomial.X i : MvPolynomial (Fin m) GF4).totalDegree :=
                  MvPolynomial.totalDegree_pow _ _
              _ = (fin3Shift2 (e i)).val := by simp [MvPolynomial.totalDegree_X]
          _ ≤ m + D := by omega
      rw [hev_eq]
      exact hreduce (m + D) g hg_deg
  -- Step 4: `W = ⊤` and dimension count!
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rcases hev_surj f with ⟨P, rfl⟩
    have hP_in : ev P ∈ spanRed P.totalDegree := hreduce P.totalDegree P le_rfl
    have hsub : spanRed P.totalDegree ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨e, _⟩, rfl⟩
      exact he_in_W e
    exact hsub hP_in
  have hrank : U.card = Module.finrank GF4 W := by
    rw [hW_top, finrank_top, Module.finrank_pi, Fintype.card_coe]
  rw [hrank]
  have hle_card : Module.finrank GF4 W ≤
      Fintype.card {e : Fin m → Fin 3 // ∑ i, (e i).val ≤ m + D} := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le _
  refine hle_card.trans ?_
  have hcard_sub : Fintype.card {e : Fin m → Fin 3 // ∑ i, (e i).val ≤ m + D} =
      (Finset.univ.filter (fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact { toFun := fun ⟨e, he⟩ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
            invFun := fun ⟨e, he⟩ => ⟨e, (Finset.mem_filter.mp he).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hcard_sub]

/-- Error-set lower bound corollary of `smolensky_gf4_three_point_card_le`. -/
theorem smolensky_gf4_three_point_error_ge {m D : ℕ}
    (U : Finset (Fin m → Fin 3)) (P₁ P₂ : MvPolynomial (Fin m) GF4)
    (hdeg₁ : P₁.totalDegree ≤ D) (hdeg₂ : P₂.totalDegree ≤ D)
    (hagree₁ : ∀ a ∈ U, P₁.eval (GF4.root3 ∘ a) = ∏ i : Fin m, GF4.root3 (a i))
    (hagree₂ : ∀ a ∈ U, P₂.eval (GF4.root3 ∘ a) = (∏ i : Fin m, GF4.root3 (a i)) ^ 2) :
    (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card ≤
    (Finset.univ \ U).card := by
  have hU := smolensky_gf4_three_point_card_le U P₁ P₂ hdeg₁ hdeg₂ hagree₁ hagree₂
  have hcompl : U.card + (Finset.univ \ U).card = 3 ^ m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have hle : U.card ≤ 3 ^ m := by
      calc
        U.card ≤ Fintype.card (Fin m → Fin 3) := Finset.card_le_univ _
        _ = 3 ^ m := by simp
    omega
  have hpart : (Finset.univ.filter (fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)).card +
      (Finset.univ.filter (fun e : Fin m → Fin 3 => m + D < ∑ i, (e i).val)).card = 3 ^ m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Fin 3)))
      (p := fun e : Fin m → Fin 3 => ∑ i, (e i).val ≤ m + D)
    simp only [not_le, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    exact h
  omega

end RazborovSmolenskyAC0p
