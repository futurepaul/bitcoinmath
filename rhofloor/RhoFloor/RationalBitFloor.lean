module

public import RhoFloor.RationalFloor

/-!
# Single-Bit Hard-Core LSB Rational-Function & Division-Circuit Floor on Bitcoin's `secp256k1`

Previous algebraic/rational modules (`AlgebraicFloor`, `RationalFloor`, `RationalHalfFloor`)
proved exponential lower bounds for polynomials and rational functions outputting the **entire
256-bit scalar** `(k : ZMod p)`. This module seals the single-bit output loophole completely:
even predicting a **single hard-core bit** — the least significant bit `k % 2` of the discrete
logarithm, under **any** two-value field encoding `c₀ ≠ c₁ ∈ 𝔽_p` (such as `{0, 1}` or `{+1, -1}`)
— with correlation `1/2 + E / (n - 1)` requires exponential rational degree, division-circuit depth,
and free-addition polynomial multiplicative depth!

## Key Proof Ingredients (Zero `sorry`, Standard Axioms Only)

1. **Negation-Pair Pigeonhole (`negation_pair_pigeonhole`):**
   Because `Secp256k1.n` is odd (`n % 2 = 1`), the involution `k ↦ n - k` partitions
   `{1, ..., n - 1}` into `(n - 1) / 2` pairs `{k, n - k}` with opposite parity
   (`k % 2 ≠ (n - k) % 2`) and negation-symmetric affine points `(ptX k, ±ptY k)`.
   Any subset `S ⊆ {1, ..., n - 1}` of size `≥ (n - 1) / 2 + E` therefore contains at least `E`
   full negation pairs `{k, n - k} ⊆ S` with `1 ≤ k ≤ (n - 1) / 2`.

2. **Univariate Odd-Degree Obstruction (`secp256k1_lsb_enc_rat_sharp_bound`):**
   Reducing `P, Q ∈ 𝔽_p[X, Y]` modulo `Y² = X³ + 7` to `A₀ + Y A₁` and `B₀ + Y B₁`, for every full
   negation pair `k ∈ P_S` we have `N_Q(x_k) = B₀(x_k)² - (x_k³ + 7) B₁(x_k)² ≠ 0` and
   `(R(x_k, y_k) - R(x_k, -y_k))² = (c₁ - c₀)² ≠ 0`, making `x_k` a root of
   `Φ(X) = (X³ + 7) (2 (A₁ B₀ - A₀ B₁))² - (c₁ - c₀)² N_Q²`.
   By `RationalFloor.odd_degree_obstruction_ne_zero`, `Φ ≠ 0` unconditionally (odd degree vs even
   degree), and by the sharp `reduceB` degree bound `2 deg(reduceB P) + 3 ≤ 3 totalDegree P`,
   `Φ.natDegree ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree`.
   Injectivity of `ptX` on `{1, ..., (n - 1) / 2}` yields:
   * **General rational functions `P / Q`:** `E ≤ 6 * max P.totalDegree Q.totalDegree`.
   * **Pure polynomials (`Q = 1`):** `E ≤ 3 * P.totalDegree`.

3. **Headline Unconditional Floors on Bitcoin's `secp256k1`:**
   * **`1/2 + 2^-64`-correlated LSB (`(n - 1) / 2 + 2 ^ 191 ≤ |S|`):**
     - Rational functions & division circuits (`RatArithCircuit`):
       **`maxDeg > 2 ^ 188`**, **`depth ≥ 189`**.
     - Polynomials & free-addition circuits (`ArithCircuit`):
       **`totalDegree > 2 ^ 189`**, **`mulDepth ≥ 190`**.
   * **Exact single-bit LSB (`S = {1, ..., n - 1}`):**
     - Rational functions & division circuits (`RatArithCircuit`):
       **`maxDeg > 2 ^ 252`**, **`depth ≥ 253`**.
     - Polynomials & free-addition circuits (`ArithCircuit`):
       **`totalDegree > 2 ^ 253`**, **`mulDepth ≥ 254`**.
-/

@[expose] public section

namespace RhoFloor.RationalBitFloor

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.RationalFloor
open scoped Polynomial

/-! ## 1. Two-Value Bit Encodings & Curve-Reduction Degree Helpers -/

/-- Canonical two-value field encoding of the least significant bit `k % 2` using arbitrary
distinct field elements `c₀, c₁ ∈ 𝔽_p` (e.g., `(0, 1)` for `{0, 1}` or `(1, -1)` for `{+1, -1}`). -/
def bitEnc (c₀ c₁ : ZMod p) (k : ℕ) : ZMod p :=
  if k % 2 = 0 then c₀ else c₁

/-- Specialization of `bitEnc` to `(0, 1)` recovers `((k % 2 : ℕ) : ZMod p)`. -/
theorem bitEnc_zero_one (k : ℕ) : bitEnc 0 1 k = ((k % 2 : ℕ) : ZMod p) := by
  unfold bitEnc
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- A rational function `(P, Q)` over `𝔽_p[X, Y]` matches the `bitEnc c₀ c₁`-encoded LSB of
`secp256k1` scalar `k`: `Q(ptX k, ptY k) ≠ 0` and
`P(ptX k, ptY k) / Q(ptX k, ptY k) = bitEnc c₀ c₁ k`. -/
def RatMatchesBitEncAt (P Q : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
  MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = bitEnc c₀ c₁ k

/-- A rational function `(P, Q)` over `𝔽_p[X, Y]` matches the least significant bit `k % 2` of
`secp256k1` scalar `k` in `𝔽_p`: `Q(ptX k, ptY k) ≠ 0` and
`P(ptX k, ptY k) / Q(ptX k, ptY k) = ((k % 2 : ℕ) : ZMod p)`. -/
def RatMatchesLSBAt (P Q : MvPolynomial (Fin 2) (ZMod p)) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
  MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = ((k % 2 : ℕ) : ZMod p)

/-- A bivariate polynomial `P ∈ 𝔽_p[X, Y]` matches the `bitEnc c₀ c₁`-encoded LSB of `k`. -/
def PolyMatchesBitEncAt (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] P = bitEnc c₀ c₁ k

/-- A bivariate polynomial `P ∈ 𝔽_p[X, Y]` matches the least significant bit `k % 2` in `𝔽_p`. -/
def PolyMatchesLSBAt (P : MvPolynomial (Fin 2) (ZMod p)) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] P = ((k % 2 : ℕ) : ZMod p)

private theorem hP_natDegree : hP.natDegree = 3 := by
  unfold hP
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

private theorem natDegree_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Sharp degree bound for the odd-in-`Y` curve-reduced coefficient `reduceB P`: whenever
`reduceB P ≠ 0`, every contributing monomial has odd `Y`-degree `m 1 = 2 q + 1 ≥ 1`, yielding
`2 * (reduceB P).natDegree + 3 ≤ 3 * P.totalDegree`. -/
theorem two_mul_natDegree_reduceB_add_three_le (P : MvPolynomial (Fin 2) (ZMod p))
    (hB : reduceB P ≠ 0) :
    2 * (reduceB P).natDegree + 3 ≤ 3 * P.totalDegree := by
  have hP_pos : 1 ≤ P.totalDegree := by
    by_contra h0
    have htd0 : P.totalDegree = 0 := by omega
    apply hB
    unfold reduceB
    refine Finset.sum_eq_zero fun m hm => ?_
    have hsum : m 0 + m 1 ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    have hm1 : m 1 = 0 := by omega
    simp [hm1]
  have hdeg : (reduceB P).natDegree ≤ (3 * P.totalDegree - 3) / 2 := by
    unfold reduceB
    apply natDegree_sum_le
    intro m hm
    split_ifs with hodd
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree ≤ 3 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree ≤
          m 0 + 3 * (m 1 / 2) := by
        have hqpow : ((Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree ≤
            (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree :=
          Polynomial.natDegree_pow_le
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

/-! ## 2. Negation-Pair Pigeonhole on `{1, ..., n - 1}` -/

/-- **Negation-Pair Pigeonhole Principle on `secp256k1`:**
Since `Secp256k1.n` is odd, `{1, ..., n - 1}` partitions into `(n - 1) / 2` negation pairs
`{k, n - k}` (`1 ≤ k ≤ (n - 1) / 2`) of opposite parity. Any subset `S ⊆ Icc 1 (n - 1)` of size
at least `(n - 1) / 2 + E` contains at least `E` full negation pairs. -/
theorem negation_pair_pigeonhole (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hcard : (n - 1) / 2 + E ≤ S.card) :
    E ≤ ((Finset.Icc 1 ((n - 1) / 2)).filter fun k => k ∈ S ∧ n - k ∈ S).card := by
  have hn_odd : n % 2 = 1 := by decide
  let half := Finset.Icc 1 ((n - 1) / 2)
  let S₁ := half.filter fun k => k ∈ S
  let S₂ := half.filter fun k => n - k ∈ S
  let S_lo := S.filter fun m => m ≤ (n - 1) / 2
  let S_hi := S.filter fun m => (n - 1) / 2 < m
  have hS_split : S.card = S_lo.card + S_hi.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext m
      simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        rcases le_or_gt m ((n - 1) / 2) with hle | hgt
        · exact Or.inl ⟨hm, hle⟩
        · exact Or.inr ⟨hm, hgt⟩
      · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [S_lo, S_hi, Finset.mem_filter] at h1 h2
      omega
  have hS₁_eq : S₁ = S_lo := by
    ext k
    simp only [S₁, S_lo, half, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hkS⟩
      exact ⟨hkS, hle⟩
    · rintro ⟨hkS, hle⟩
      have hk_icc := Finset.mem_Icc.mp (hS_sub hkS)
      exact ⟨⟨hk_icc.1, hle⟩, hkS⟩
  have hS₂_card : S₂.card = S_hi.card := by
    refine Finset.card_bij (fun k _ => n - k) ?_ ?_ ?_
    · intro k hk
      simp only [S₂, S_hi, half, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨hk.2, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [S₂, half, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro m hm
      simp only [S_hi, Finset.mem_filter] at hm
      have hm_icc := Finset.mem_Icc.mp (hS_sub hm.1)
      refine ⟨n - m, ?_, by omega⟩
      simp only [S₂, half, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hsub : n - (n - m) = m := by omega
      rw [hsub]
      exact hm.1
  have hS_sum : S.card = S₁.card + S₂.card := by
    rw [hS_split, hS₁_eq, hS₂_card]
  have hpair_eq : S₁ ∩ S₂ = half.filter fun k => k ∈ S ∧ n - k ∈ S := by
    ext k
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hunion_sub : S₁ ∪ S₂ ⊆ half := by
    intro k hk
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter] at hk
    rcases hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hunion_le : (S₁ ∪ S₂).card ≤ (n - 1) / 2 := by
    calc (S₁ ∪ S₂).card ≤ half.card := Finset.card_le_card hunion_sub
      _ = (n - 1) / 2 := by simp only [half, Nat.card_Icc]; omega
  have hie := Finset.card_union_add_card_inter S₁ S₂
  rw [hpair_eq] at hie
  dsimp only [half] at hie
  omega

/-! ## 3. Core Univariate Odd-Degree Obstruction for Any Two-Value Bit Encoding -/

private theorem bitEnc_sub_sq_neg (c₀ c₁ : ZMod p) {k : ℕ} (hkn : k < n) :
    (bitEnc c₀ c₁ k - bitEnc c₀ c₁ (n - k)) ^ 2 = (c₁ - c₀) ^ 2 := by
  have hn_odd : n % 2 = 1 := by decide
  unfold bitEnc
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · have hneg1 : (n - k) % 2 = 1 := by omega
    simp only [h0, ↓reduceIte, hneg1, one_ne_zero]
    ring
  · have hneg0 : (n - k) % 2 = 0 := by omega
    simp only [h1, one_ne_zero, ↓reduceIte, hneg0]

/-- **Sharp Master Single-Bit Rational Advantage Bound on `secp256k1`:**
For ANY distinct field encodings `c₀ ≠ c₁ ∈ 𝔽_p`, ANY bivariate rational function `P / Q`, and
ANY subset `S ⊆ {1, ..., n - 1}` of size `≥ (n - 1) / 2 + E` on which `P / Q` computes
`bitEnc c₀ c₁ k` without dividing by zero:
`E ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree`.
In particular, `E ≤ 6 * max P.totalDegree Q.totalDegree` for general rational functions AND
`E ≤ 3 * P.totalDegree` for polynomials (`Q = 1`). -/
theorem secp256k1_lsb_enc_rat_sharp_bound (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesBitEncAt P Q c₀ c₁ k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    E ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree := by
  by_cases hE0 : E = 0
  · rw [hE0]; exact Nat.zero_le _
  have hn_odd : n % 2 = 1 := by decide
  let P_S := (Finset.Icc 1 ((n - 1) / 2)).filter fun k => k ∈ S ∧ n - k ∈ S
  have hP_S_card : E ≤ P_S.card := negation_pair_pigeonhole S E hS_sub hadv
  have hP_S_ne : P_S.Nonempty := Finset.card_pos.mp (by omega)
  set A₀ : (ZMod p)[X] := reduceA P
  set A₁ : (ZMod p)[X] := reduceB P
  set B₀ : (ZMod p)[X] := reduceA Q
  set B₁ : (ZMod p)[X] := reduceB Q
  set N_Q : (ZMod p)[X] := B₀ ^ 2 - hP * B₁ ^ 2
  set M : (ZMod p)[X] := A₁ * B₀ - A₀ * B₁
  set Φ : (ZMod p)[X] :=
    hP * (Polynomial.C 2 * M) ^ 2 - Polynomial.C ((c₁ - c₀) ^ 2) * N_Q ^ 2
  -- Helper: on every `1 ≤ k < n`, `N_Q(ptX k) = Q(kG) * Q((n - k)G)`.
  have hNQ_eval : ∀ {k : ℕ}, 1 ≤ k → k < n →
      N_Q.eval (ptX k) =
        MvPolynomial.eval ![ptX k, ptY k] Q *
          MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q := by
    intro k hk1 hkn
    obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
    have hneg := pt_neg hk1 hkn
    rw [eval_reduce_eq Q hcurve, hneg.1, hneg.2,
      eval_reduce_eq Q (by rw [neg_sq]; exact hcurve)]
    simp only [N_Q, hP, B₀, B₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination (reduceB Q).eval (ptX k) ^ 2 * hcurve
  -- Step 1: `N_Q ≠ 0`, witnessed by evaluating at any full negation pair `k₀ ∈ P_S`.
  have hNQ_ne : N_Q ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := hP_S_ne
    simp only [P_S, Finset.mem_filter, Finset.mem_Icc] at hk₀
    have hk₀_n : k₀ < n := by omega
    have hq1 : MvPolynomial.eval ![ptX k₀, ptY k₀] Q ≠ 0 := (hS_match k₀ hk₀.2.1).1
    have hq2 : MvPolynomial.eval ![ptX (n - k₀), ptY (n - k₀)] Q ≠ 0 :=
      (hS_match (n - k₀) hk₀.2.2).1
    intro h0
    have hval := congrArg (Polynomial.eval (ptX k₀)) h0
    rw [Polynomial.eval_zero, hNQ_eval hk₀.1.1 hk₀_n] at hval
    exact mul_ne_zero hq1 hq2 hval
  -- Step 2: `Φ ≠ 0` unconditionally via the 3-line odd-vs-even degree obstruction!
  have hc_sq_ne : (c₁ - c₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc.symm)
  have hΦ_ne : Φ ≠ 0 := odd_degree_obstruction_ne_zero hNQ_ne hc_sq_ne
  -- Step 3: Every `ptX k` for `k ∈ P_S` is a root of `Φ`.
  have hΦ_root : ∀ k ∈ P_S, Φ.eval (ptX k) = 0 := by
    intro k hk
    simp only [P_S, Finset.mem_filter, Finset.mem_Icc] at hk
    have hkn : k < n := by omega
    obtain ⟨_, _, _, hcurve⟩ := pt_spec hk.1.1 hkn
    have hneg := pt_neg hk.1.1 hkn
    have hm1 := hS_match k hk.2.1
    have hm2 := hS_match (n - k) hk.2.2
    have hp1 : MvPolynomial.eval ![ptX k, ptY k] P =
        bitEnc c₀ c₁ k * MvPolynomial.eval ![ptX k, ptY k] Q :=
      (div_eq_iff hm1.1).mp hm1.2
    have hp2 : MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P =
        bitEnc c₀ c₁ (n - k) * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q :=
      (div_eq_iff hm2.1).mp hm2.2
    have hcross_val :
        MvPolynomial.eval ![ptX k, ptY k] P * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q -
          MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P * MvPolynomial.eval ![ptX k, ptY k] Q =
        (bitEnc c₀ c₁ k - bitEnc c₀ c₁ (n - k)) * N_Q.eval (ptX k) := by
      rw [hp1, hp2, hNQ_eval hk.1.1 hkn]
      ring
    have hcross_poly :
        MvPolynomial.eval ![ptX k, ptY k] P * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q -
          MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P * MvPolynomial.eval ![ptX k, ptY k] Q =
        ptY k * (2 * M.eval (ptX k)) := by
      rw [eval_reduce_eq P hcurve, eval_reduce_eq Q hcurve, hneg.1, hneg.2,
        eval_reduce_eq P (by rw [neg_sq]; exact hcurve),
        eval_reduce_eq Q (by rw [neg_sq]; exact hcurve)]
      simp only [M, A₀, A₁, B₀, B₁, Polynomial.eval_sub, Polynomial.eval_mul]
      ring
    have hlin : ptY k * (2 * M.eval (ptX k)) =
        (bitEnc c₀ c₁ k - bitEnc c₀ c₁ (n - k)) * N_Q.eval (ptX k) :=
      hcross_poly.symm.trans hcross_val
    have hsq := congrArg (· ^ 2) hlin
    simp only [mul_pow] at hsq
    rw [hcurve, bitEnc_sub_sq_neg c₀ c₁ hkn] at hsq
    simp only [Φ, hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination hsq
  -- Step 4: Sharp degree bound `Φ.natDegree ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree`.
  have hA₀_deg : 2 * A₀.natDegree ≤ 3 * P.totalDegree := two_mul_natDegree_reduceA_le P
  have hB₀_deg : 2 * B₀.natDegree ≤ 3 * Q.totalDegree := two_mul_natDegree_reduceA_le Q
  have hNQ_deg : N_Q.natDegree ≤ 3 * Q.totalDegree := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_pow_le (p := B₀) (n := 2)
      omega
    · by_cases hB₁0 : B₁ = 0
      · simp [hB₁0]
      · have hB₁_deg : 2 * B₁.natDegree + 3 ≤ 3 * Q.totalDegree :=
          two_mul_natDegree_reduceB_add_three_le Q hB₁0
        have h1 := Polynomial.natDegree_mul_le (p := hP) (q := B₁ ^ 2)
        have h2 := Polynomial.natDegree_pow_le (p := B₁) (n := 2)
        rw [hP_natDegree] at h1
        omega
  have hM_term1 : A₁ * B₀ ≠ 0 →
      2 * (A₁ * B₀).natDegree + 3 ≤ 3 * P.totalDegree + 3 * Q.totalDegree := by
    intro hne
    have hA₁0 : A₁ ≠ 0 := left_ne_zero_of_mul hne
    have hA₁_deg : 2 * A₁.natDegree + 3 ≤ 3 * P.totalDegree :=
      two_mul_natDegree_reduceB_add_three_le P hA₁0
    have hmul := Polynomial.natDegree_mul_le (p := A₁) (q := B₀)
    omega
  have hM_term2 : A₀ * B₁ ≠ 0 →
      2 * (A₀ * B₁).natDegree + 3 ≤ 3 * P.totalDegree + 3 * Q.totalDegree := by
    intro hne
    have hB₁0 : B₁ ≠ 0 := right_ne_zero_of_mul hne
    have hB₁_deg : 2 * B₁.natDegree + 3 ≤ 3 * Q.totalDegree :=
      two_mul_natDegree_reduceB_add_three_le Q hB₁0
    have hmul := Polynomial.natDegree_mul_le (p := A₀) (q := B₁)
    omega
  have hLHS_deg : (hP * (Polynomial.C 2 * M) ^ 2).natDegree ≤
      3 * P.totalDegree + 3 * Q.totalDegree := by
    by_cases hM0 : M = 0
    · simp [hM0]
    · have hM_deg : 2 * M.natDegree + 3 ≤ 3 * P.totalDegree + 3 * Q.totalDegree := by
        by_cases h1 : A₁ * B₀ = 0
        · have h2 : A₀ * B₁ ≠ 0 := by
            intro h20; apply hM0; dsimp only [M]; rw [h1, h20, sub_self]
          have hMeq : M = -(A₀ * B₁) := by dsimp only [M]; rw [h1, zero_sub]
          rw [hMeq, Polynomial.natDegree_neg]
          exact hM_term2 h2
        · by_cases h2 : A₀ * B₁ = 0
          · have hMeq : M = A₁ * B₀ := by dsimp only [M]; rw [h2, sub_zero]
            rw [hMeq]
            exact hM_term1 h1
          · have hb1 := hM_term1 h1
            have hb2 := hM_term2 h2
            have hsub : M.natDegree ≤ max (A₁ * B₀).natDegree (A₀ * B₁).natDegree :=
              Polynomial.natDegree_sub_le (A₁ * B₀) (A₀ * B₁)
            omega
      have h1 := Polynomial.natDegree_mul_le (p := hP) (q := (Polynomial.C 2 * M) ^ 2)
      have h2 := Polynomial.natDegree_pow_le (p := Polynomial.C 2 * M) (n := 2)
      have h3 := Polynomial.natDegree_mul_le (p := Polynomial.C (2 : ZMod p)) (q := M)
      rw [hP_natDegree] at h1
      simp only [Polynomial.natDegree_C] at h3
      omega
  have hΦ_deg : Φ.natDegree ≤ 3 * Q.totalDegree + 3 * max P.totalDegree Q.totalDegree := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have hPmax : P.totalDegree ≤ max P.totalDegree Q.totalDegree := le_max_left _ _
      omega
    · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C ((c₁ - c₀) ^ 2)) (q := N_Q ^ 2)
      have h2 := Polynomial.natDegree_pow_le (p := N_Q) (n := 2)
      have hQmax : Q.totalDegree ≤ max P.totalDegree Q.totalDegree := le_max_right _ _
      simp only [Polynomial.natDegree_C] at h1
      omega
  -- Step 5: Map `P_S` injectively via `ptX` into `Φ.roots` and apply `card_le_degree_of_subset_roots`.
  let Z : Finset (ZMod p) := P_S.image ptX
  have hZcard : Z.card = P_S.card :=
    Finset.card_image_of_injOn (ptX_injOn_half.mono (by exact_mod_cast Finset.filter_subset _ _))
  have hZ_roots : ∀ z ∈ Z, z ∈ Φ.roots := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨k, hk, rfl⟩
    rw [Polynomial.mem_roots hΦ_ne, Polynomial.IsRoot.def]
    exact hΦ_root k hk
  have hcard_le : Z.card ≤ Φ.natDegree :=
    Polynomial.card_le_degree_of_subset_roots fun z hz => hZ_roots z hz
  rw [hZcard] at hcard_le
  omega

/-! ## 4. Headline General Advantage Bounds (Rational & Polynomial) -/

/-- **Unconditional Single-Bit Rational Advantage Bound (Any Two-Value Encoding `c₀ ≠ c₁`):**
If `P / Q` matches `bitEnc c₀ c₁ k` on `S ⊆ Icc 1 (n - 1)` with `(n - 1) / 2 + E ≤ S.card`,
then `E ≤ 6 * max P.totalDegree Q.totalDegree`. -/
theorem secp256k1_lsb_enc_rat_advantage_bound (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesBitEncAt P Q c₀ c₁ k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    E ≤ 6 * max P.totalDegree Q.totalDegree := by
  have h := secp256k1_lsb_enc_rat_sharp_bound P Q c₀ c₁ hc S E hS_sub hS_match hadv
  have hQmax : Q.totalDegree ≤ max P.totalDegree Q.totalDegree := le_max_right _ _
  omega

/-- **Unconditional Single-Bit LSB Rational Advantage Bound (`((k % 2 : ℕ) : ZMod p)`):**
If `P / Q` matches `((k % 2 : ℕ) : ZMod p)` on `S ⊆ Icc 1 (n - 1)` with
`(n - 1) / 2 + E ≤ S.card`, then `E ≤ 6 * max P.totalDegree Q.totalDegree`. -/
theorem secp256k1_lsb_rat_advantage_bound (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesLSBAt P Q k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    E ≤ 6 * max P.totalDegree Q.totalDegree :=
  secp256k1_lsb_enc_rat_advantage_bound P Q 0 1 zero_ne_one S E hS_sub
    (fun k hk => ⟨(hS_match k hk).1, (hS_match k hk).2.trans (bitEnc_zero_one k).symm⟩) hadv

/-- **Unconditional Single-Bit Polynomial Advantage Bound (Any Two-Value Encoding `c₀ ≠ c₁`):**
For pure polynomials (`Q = 1`), the factor improves by `2×` to **`E ≤ 3 * P.totalDegree`**! -/
theorem secp256k1_lsb_enc_poly_advantage_bound (P : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesBitEncAt P c₀ c₁ k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    E ≤ 3 * P.totalDegree := by
  have h := secp256k1_lsb_enc_rat_sharp_bound P 1 c₀ c₁ hc S E hS_sub
    (fun k hk => by
      refine ⟨by simp, ?_⟩
      simp only [map_one, div_one]
      exact hS_match k hk) hadv
  simp only [MvPolynomial.totalDegree_one, mul_zero, zero_add] at h
  omega

/-- **Unconditional Single-Bit LSB Polynomial Advantage Bound (`((k % 2 : ℕ) : ZMod p)`):**
If `P ∈ 𝔽_p[X, Y]` matches `((k % 2 : ℕ) : ZMod p)` on `S ⊆ Icc 1 (n - 1)` with
`(n - 1) / 2 + E ≤ S.card`, then **`E ≤ 3 * P.totalDegree`**. -/
theorem secp256k1_lsb_poly_advantage_bound (P : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (E : ℕ)
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesLSBAt P k)
    (hadv : (n - 1) / 2 + E ≤ S.card) :
    E ≤ 3 * P.totalDegree :=
  secp256k1_lsb_enc_poly_advantage_bound P 0 1 zero_ne_one S E hS_sub
    (fun k hk => (hS_match k hk).trans (bitEnc_zero_one k).symm) hadv

/-! ## 5. Concrete Exponential Degree & Circuit-Depth Floors on Bitcoin's `secp256k1` -/

/-! ### 5a. Tiny-Advantage (`1/2 + 2^-64`-Correlated: `(n - 1) / 2 + 2 ^ 191 ≤ S.card`) -/

/-- Even a `2^-64`-advantage single-bit rational predictor under any encoding `c₀ ≠ c₁`
(`(n - 1) / 2 + 2 ^ 191 ≤ S.card`, note `2 ^ 191 < (n - 1) / 2 ^ 64`) requires
**`2 ^ 188 < max P.totalDegree Q.totalDegree`**. -/
theorem secp256k1_lsb_enc_tiny_adv_rat_degree (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesBitEncAt P Q c₀ c₁ k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 188 < max P.totalDegree Q.totalDegree := by
  have h := secp256k1_lsb_enc_rat_advantage_bound P Q c₀ c₁ hc S (2 ^ 191) hS_sub hS_match hadv
  have hpow : 6 * 2 ^ 188 < 2 ^ 191 := by
    have hsplit : (2 : ℕ) ^ 191 = 8 * 2 ^ 188 := by
      rw [show (191 : ℕ) = 3 + 188 from rfl, pow_add]; norm_num
    have hpos : 0 < (2 : ℕ) ^ 188 := Nat.pos_of_ne_zero (by positivity)
    omega
  omega

/-- **Tiny-Advantage Single-Bit LSB Rational Degree Floor (`1/2 + 2^-64` correlation):**
Even predicting `k % 2` on `(n - 1) / 2 + 2 ^ 191` keys forces
**`2 ^ 188 < max P.totalDegree Q.totalDegree`**. -/
theorem secp256k1_lsb_tiny_adv_rat_degree (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, RatMatchesLSBAt P Q k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 188 < max P.totalDegree Q.totalDegree :=
  secp256k1_lsb_enc_tiny_adv_rat_degree P Q 0 1 zero_ne_one S hS_sub
    (fun k hk => ⟨(hS_match k hk).1, (hS_match k hk).2.trans (bitEnc_zero_one k).symm⟩) hadv

/-- Even a `2^-64`-advantage single-bit `RatArithCircuit` predictor under any encoding `c₀ ≠ c₁`
must have **`189 ≤ C.depth`**. -/
theorem secp256k1_lsb_enc_tiny_adv_rat_depth (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.evalOpt (ptX k) (ptY k) = some (bitEnc c₀ c₁ k))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    189 ≤ C.depth := by
  have hrat : ∀ k ∈ S, RatMatchesBitEncAt C.toRat.1 C.toRat.2 c₀ c₁ k := fun k hk =>
    C.evalOpt_eq_div (ptX k) (ptY k) (bitEnc c₀ c₁ k) (hS_match k hk)
  have hgt := secp256k1_lsb_enc_tiny_adv_rat_degree C.toRat.1 C.toRat.2 c₀ c₁ hc S hS_sub hrat hadv
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Tiny-Advantage Single-Bit LSB Division-Circuit Depth Floor (`1/2 + 2^-64` correlation):**
Every fan-in-2 arithmetic circuit over `𝔽_p` **with field-division (`/`) gates** achieving
`1/2 + 2^-64` correlation with `k % 2` (`(n - 1) / 2 + 2 ^ 191 ≤ S.card`) must have
**`189 ≤ C.depth`**. -/
theorem secp256k1_lsb_tiny_adv_rat_depth (C : RatArithCircuit)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.evalOpt (ptX k) (ptY k) = some ((k % 2 : ℕ) : ZMod p))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    189 ≤ C.depth :=
  secp256k1_lsb_enc_tiny_adv_rat_depth C 0 1 zero_ne_one S hS_sub
    (fun k hk => by rw [bitEnc_zero_one]; exact hS_match k hk) hadv

/-! ### 5b. Exact Single-Bit LSB (`S = Icc 1 (n - 1)`, `E = (n - 1) / 2`) -/

/-- Exact single-bit rational computation under any encoding `c₀ ≠ c₁` requires
**`2 ^ 252 < max P.totalDegree Q.totalDegree`**. -/
theorem secp256k1_lsb_enc_exact_rat_degree (P Q : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesBitEncAt P Q c₀ c₁ k) :
    2 ^ 252 < max P.totalDegree Q.totalDegree := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  have h := secp256k1_lsb_enc_rat_advantage_bound P Q c₀ c₁ hc (Finset.Icc 1 (n - 1)) ((n - 1) / 2)
    (Finset.Subset.refl _)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact hPQ k hk.1 (by omega))
    (by rw [hcard]; omega)
  have hbound : 6 * 2 ^ 252 < (n - 1) / 2 := by decide
  omega

/-- **Exact Single-Bit LSB Rational Degree Floor on Bitcoin's `secp256k1`:**
Every rational function `P / Q` computing exact `k % 2` on all non-zero points of `⟨G⟩` satisfies
**`2 ^ 252 < max P.totalDegree Q.totalDegree`**. -/
theorem secp256k1_lsb_exact_rat_degree (P Q : MvPolynomial (Fin 2) (ZMod p))
    (hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesLSBAt P Q k) :
    2 ^ 252 < max P.totalDegree Q.totalDegree :=
  secp256k1_lsb_enc_exact_rat_degree P Q 0 1 zero_ne_one
    (fun k hk1 hkn => ⟨(hPQ k hk1 hkn).1, (hPQ k hk1 hkn).2.trans (bitEnc_zero_one k).symm⟩)

/-- Exact single-bit `RatArithCircuit` computation under any encoding `c₀ ≠ c₁` requires
**`253 ≤ C.depth`**. -/
theorem secp256k1_lsb_enc_exact_rat_depth (C : RatArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.evalOpt (ptX k) (ptY k) = some (bitEnc c₀ c₁ k)) :
    253 ≤ C.depth := by
  have hPQ : ∀ k : ℕ, 1 ≤ k → k < n → RatMatchesBitEncAt C.toRat.1 C.toRat.2 c₀ c₁ k :=
    fun k hk1 hkn => C.evalOpt_eq_div (ptX k) (ptY k) (bitEnc c₀ c₁ k) (hC k hk1 hkn)
  have hgt := secp256k1_lsb_enc_exact_rat_degree C.toRat.1 C.toRat.2 c₀ c₁ hc hPQ
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Exact Single-Bit LSB Division-Circuit Depth Floor on Bitcoin's `secp256k1`:**
Every fan-in-2 arithmetic circuit over `𝔽_p` **with field-division (`/`) gates** computing exact
`k % 2` on all non-zero points of `⟨G⟩` must have **`253 ≤ C.depth`**. -/
theorem secp256k1_lsb_exact_rat_depth (C : RatArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.evalOpt (ptX k) (ptY k) = some ((k % 2 : ℕ) : ZMod p)) :
    253 ≤ C.depth :=
  secp256k1_lsb_enc_exact_rat_depth C 0 1 zero_ne_one
    (fun k hk1 hkn => by rw [bitEnc_zero_one]; exact hC k hk1 hkn)

/-! ### 5c. Pure Polynomials & Free-Addition `ArithCircuit.mulDepth` Floors (`Q = 1`) -/

/-- Even a `2^-64`-advantage single-bit polynomial predictor under any encoding `c₀ ≠ c₁` requires
**`2 ^ 189 < P.totalDegree`**. -/
theorem secp256k1_lsb_enc_tiny_adv_poly_degree (P : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesBitEncAt P c₀ c₁ k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 189 < P.totalDegree := by
  have h := secp256k1_lsb_enc_poly_advantage_bound P c₀ c₁ hc S (2 ^ 191) hS_sub hS_match hadv
  have hpow : 3 * 2 ^ 189 < 2 ^ 191 := by
    have hsplit : (2 : ℕ) ^ 191 = 4 * 2 ^ 189 := by
      rw [show (191 : ℕ) = 2 + 189 from rfl, pow_add]; norm_num
    have hpos : 0 < (2 : ℕ) ^ 189 := Nat.pos_of_ne_zero (by positivity)
    omega
  omega

/-- **Tiny-Advantage Single-Bit LSB Polynomial Degree Floor (`1/2 + 2^-64` correlation):**
Every polynomial `P ∈ 𝔽_p[X, Y]` predicting `k % 2` on `(n - 1) / 2 + 2 ^ 191` keys satisfies
**`2 ^ 189 < P.totalDegree`**. -/
theorem secp256k1_lsb_tiny_adv_poly_degree (P : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, PolyMatchesLSBAt P k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    2 ^ 189 < P.totalDegree :=
  secp256k1_lsb_enc_tiny_adv_poly_degree P 0 1 zero_ne_one S hS_sub
    (fun k hk => (hS_match k hk).trans (bitEnc_zero_one k).symm) hadv

/-- Even with FREE `+` and `-` gates, a `2^-64`-advantage single-bit `ArithCircuit` predictor under
any encoding `c₀ ≠ c₁` must have **`190 ≤ C.mulDepth`**. -/
theorem secp256k1_lsb_enc_tiny_adv_poly_mulDepth (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.eval (ptX k) (ptY k) = bitEnc c₀ c₁ k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    190 ≤ C.mulDepth := by
  have hpoly : ∀ k ∈ S, PolyMatchesBitEncAt C.toPoly c₀ c₁ k := fun k hk => by
    unfold PolyMatchesBitEncAt
    rw [← C.eval_eq_toPoly]
    exact hS_match k hk
  have hgt := secp256k1_lsb_enc_tiny_adv_poly_degree C.toPoly c₀ c₁ hc S hS_sub hpoly hadv
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 189 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Tiny-Advantage Single-Bit LSB Free-Addition Multiplicative Depth Floor:**
Even with FREE unbounded-depth `+` and `-` gates, any `ArithCircuit` achieving `1/2 + 2^-64`
correlation with `k % 2` (`(n - 1) / 2 + 2 ^ 191 ≤ S.card`) must have **`190 ≤ C.mulDepth`**. -/
theorem secp256k1_lsb_tiny_adv_poly_mulDepth (C : ArithCircuit)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, C.eval (ptX k) (ptY k) = ((k % 2 : ℕ) : ZMod p))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    190 ≤ C.mulDepth :=
  secp256k1_lsb_enc_tiny_adv_poly_mulDepth C 0 1 zero_ne_one S hS_sub
    (fun k hk => (hS_match k hk).trans (bitEnc_zero_one k).symm) hadv

/-- Exact single-bit polynomial computation under any encoding `c₀ ≠ c₁` requires
**`2 ^ 253 < P.totalDegree`**. -/
theorem secp256k1_lsb_enc_exact_poly_degree (P : MvPolynomial (Fin 2) (ZMod p))
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hP : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesBitEncAt P c₀ c₁ k) :
    2 ^ 253 < P.totalDegree := by
  have hn_odd : n % 2 = 1 := by decide
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  have h := secp256k1_lsb_enc_poly_advantage_bound P c₀ c₁ hc (Finset.Icc 1 (n - 1)) ((n - 1) / 2)
    (Finset.Subset.refl _)
    (fun k hk => by rw [Finset.mem_Icc] at hk; exact hP k hk.1 (by omega))
    (by rw [hcard]; omega)
  have hbound : 3 * 2 ^ 253 < (n - 1) / 2 := by decide
  omega

/-- **Exact Single-Bit LSB Polynomial Degree Floor on Bitcoin's `secp256k1`:**
Every polynomial `P ∈ 𝔽_p[X, Y]` computing exact `k % 2` on all non-zero points of `⟨G⟩` satisfies
**`2 ^ 253 < P.totalDegree`**. -/
theorem secp256k1_lsb_exact_poly_degree (P : MvPolynomial (Fin 2) (ZMod p))
    (hP : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesLSBAt P k) :
    2 ^ 253 < P.totalDegree :=
  secp256k1_lsb_enc_exact_poly_degree P 0 1 zero_ne_one
    (fun k hk1 hkn => (hP k hk1 hkn).trans (bitEnc_zero_one k).symm)

/-- Even with FREE `+` and `-` gates, exact single-bit `ArithCircuit` computation under any
encoding `c₀ ≠ c₁` requires **`254 ≤ C.mulDepth`**. -/
theorem secp256k1_lsb_enc_exact_poly_mulDepth (C : ArithCircuit)
    (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.eval (ptX k) (ptY k) = bitEnc c₀ c₁ k) :
    254 ≤ C.mulDepth := by
  have hpoly : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesBitEncAt C.toPoly c₀ c₁ k :=
    fun k hk1 hkn => by
      unfold PolyMatchesBitEncAt
      rw [← C.eval_eq_toPoly]
      exact hC k hk1 hkn
  have hgt := secp256k1_lsb_enc_exact_poly_degree C.toPoly c₀ c₁ hc hpoly
  have hle := C.totalDegree_le_two_pow_mulDepth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.mulDepth ≤ 2 ^ 253 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Exact Single-Bit LSB Free-Addition Multiplicative Depth Floor on Bitcoin's `secp256k1`:**
Even with FREE unbounded-depth `+` and `-` gates, any `ArithCircuit` computing exact `k % 2` on
all non-zero points of `⟨G⟩` must have **`254 ≤ C.mulDepth`**. -/
theorem secp256k1_lsb_exact_poly_mulDepth (C : ArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.eval (ptX k) (ptY k) = ((k % 2 : ℕ) : ZMod p)) :
    254 ≤ C.mulDepth :=
  secp256k1_lsb_enc_exact_poly_mulDepth C 0 1 zero_ne_one
    (fun k hk1 hkn => (hC k hk1 hkn).trans (bitEnc_zero_one k).symm)

end RhoFloor.RationalBitFloor
