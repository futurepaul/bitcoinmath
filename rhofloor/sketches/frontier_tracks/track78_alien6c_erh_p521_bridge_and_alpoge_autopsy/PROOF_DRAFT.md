# Track 78 proof draft

The signature excerpts below are taken from the Lean sources. Each uses the imports, open namespaces, and section variables of the named module. The ERH bridges live in `ERHBridge`. The remaining results live in `RhoFloor.Frontier.Track78`. All analytic conclusions depending on ERH take the proposition as an argument.

## 1. Statement bridges · Track78ERH

The definitions follow the supplied `ERHBridge.lean`. The analytic argument uses the following statement inside `ExtendedRiemannHypothesis`.

```lean
def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)
```

The identity theorem on the connected punctured plane propagates equality from a neighborhood of 2. The OAI and FC predicates agree by definition. For Alpöge’s witness divide by s − 1 off the pole and compare with a candidate FC continuation. The CM predicate already supplies a continuation off the pole. Restricting the universal FC assertion gives the Green 93 hypothesis.

```lean
theorem eqOn_compl_one (g Z W : ℂ → ℂ)
    (hZ : DifferentiableOn ℂ Z {1}ᶜ) (hZg : ∀ s : ℂ, 1 < s.re → Z s = g s)
    (hW : DifferentiableOn ℂ W {1}ᶜ) (hWg : ∀ s : ℂ, 1 < s.re → W s = g s) :
    Set.EqOn Z W {1}ᶜ

theorem oai_iff_fc (K : Type*) [Field K] [NumberField K] :
    OAI.NumberTheory.ERH.ExtendedRiemannHypothesis K ↔ FC.ERH.ExtendedRiemannHypothesis K

theorem fc_of_alpoge (h : ExtendedRiemannHypothesis.Statement)
    (K : Type) [Field K] [NumberField K] : FC.ERH.ExtendedRiemannHypothesis K

theorem fc_of_cm (K : Type) [Field K] [NumberField K] (h : CM.DedekindZetaZerosOnLine K) :
    FC.ERH.ExtendedRiemannHypothesis K

theorem green93_of_fc (h : ∀ (K : Type) [Field K] [NumberField K],
    FC.ERH.ExtendedRiemannHypothesis K) : FC.Green93.ZeroOneRootFieldsRH
```

The specializations `fc_of_cm_totallyReal` and `fc_of_cm_cm` retain their field hypotheses. These implications do not establish existence of an entire continuation from the FC zero predicate.

## 2. The field and residue · Track78Field, Track78P521

```lean
structure Fundamental (D : ℕ) : Prop where
  large : 4 < D
  squarefree : Squarefree D
  residue : D % 4 = 3

def coeff (D : ℕ) : ℤ := -((D / 4 : ℕ) : ℤ) - 1

abbrev Order (D : ℕ) := QuadraticAlgebra ℤ (coeff D) 1
abbrev K (D : ℕ) := QuadraticAlgebra ℚ (coeff D) ((1 : ℤ) : ℚ)
```

The generator ω satisfies ω² = ω − (D+1)/4 under the congruence hypothesis. The negative polynomial discriminant gives the field instance. The element ω − star ω squares to −D. The full integer ring is identified by `orderEquiv` using `fundamental_discr`. Transporting the basis gives the signed discriminant. A real embedding would take a square to a negative number. Degree two then forces one complex place. The regulator determinant has size zero. In the order, four times the norm equals trace squared plus D times the square of the second coordinate. The norm of a unit forces that coordinate to vanish, leaving only ±1.

The following results use the section variable `h` throughout.

```lean
variable {D : ℕ} (h : Fundamental D)
include h

theorem root_sq : ∃ x : K D, x ^ 2 = -(D : K D)

theorem real_places : nrRealPlaces (K D) = 0

theorem complex_places : nrComplexPlaces (K D) = 1

theorem regulator_one : regulator (K D) = 1

theorem torsion_two : torsionOrder (K D) = 2

theorem field_discr : NumberField.discr (K D) = -(D : ℤ)

theorem residue_formula :
    dedekindZeta_residue (K D) = Real.pi * (classNumber (K D) : ℝ) / Real.sqrt D
```

The general formula specializes Mathlib’s residue definition. In `value_at_one`, uniqueness of a right-hand limit compares continuity of Z with `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`. Thus no evaluation of the underlying Dirichlet series at its pole is required.

```lean
theorem value_at_one (F : Type) [Field F] [NumberField F] (Z : ℂ → ℂ)
    (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta F s) :
    Z 1 = (dedekindZeta_residue F : ℂ)

theorem erh_continuation {D : ℕ} (h : Fundamental D) (erh : ExtendedRiemannHypothesis.Statement) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta (K D) s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ∧
      Z 1 = (Real.pi * classNumber (K D) / Real.sqrt D : ℂ)
```

For P-521, `p521_fundamental` applies `p521_exact_conductor_one` to every square divisor and checks the congruence directly. The field abbreviation is `K521 := K p521_cm_disc`. The earlier `p521_cm_disc_audit` gives the strict size inequality.

```lean
theorem p521_fundamental : Fundamental p521_cm_disc

theorem p521_invariants :
    NumberField K521 ∧ nrRealPlaces K521 = 0 ∧ nrComplexPlaces K521 = 1 ∧
    regulator K521 = 1 ∧ torsionOrder K521 = 2 ∧
    |discr K521| = (p521_cm_disc : ℤ) ∧ 2 ^ 522 < p521_cm_disc ∧
    dedekindZeta_residue K521 = Real.pi * classNumber K521 / Real.sqrt p521_cm_disc

theorem p521_continuation (erh : ExtendedRiemannHypothesis.Statement) :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K521 s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) ∧
      Z 1 = (Real.pi * classNumber K521 / Real.sqrt p521_cm_disc : ℂ)
```

## 3. Effective ideal counting · Track78Lattice, Track78IdealClass, Track78Estimate

Fix a nonzero ideal J representing the inverse of class C. Write m for its norm. Let N(r) count the elements of the corresponding order ideal in the closed complex disc of radius r, including zero. Mathlib’s class count and fundamental cone, together with the two units, give the exact conversion in `point_count`. The density of N(r) is 2π/(m√D) by `class_limit` and `lattice_density`.

For k = mt + 1, the map
`(x, i, j) ↦ kx + m(i + jω)`
is bijective for 0 ≤ i,j < k. In each coordinate m is invertible modulo k. Membership in J is preserved in both directions since m belongs to J and k acts as 1 modulo J. The displacement has norm at most kR when R ≥ m(1 + ‖ω‖). The lemmas `dilate_injective`, `dilate_surjective`, `dilate_mem`, `digit_le` and `dilate_bound` give both comparisons. Dividing the counts by k² and passing to the limit gives `points_sandwich` for density c and r > 0.

$$N(r) \le c(r+R)^2, \qquad c r^2 \le N(r+R).$$

The Minkowski representative in `small_ideal` has m ≤ √D. Using `omega_bound`, expanding the squares at radius √(mx), and accounting for zero gives a uniform discrepancy. Here `mainCoeff D = Real.pi / Real.sqrt D`.

```lean
variable {D : ℕ} (h : Fundamental D)
include h in
theorem class_discrepancy (C : Cl D) {x : ℝ} (hx : 1 ≤ x) :
    |(classCount C x : ℝ) - mainCoeff D*x| ≤
      9 * mainCoeff D * D * Real.sqrt D * Real.sqrt x
```

## 4. Analytic continuation and growth · Track78Mellin, Track78Zeta, Track78Harnack, Track78Bound

Write c for the residue. Sum over all classes using `sum_classes` and `coeffs_sum`. The coefficient at n counts ideals of norm n. For t ≥ 1 the discrepancy E(t) of their cumulative count from ct satisfies |E(t)| ≤ 9cD√D√t. Only positive indices occur in the cumulative sum.

The transform integrates E(t)t^(−s−1) from 1 to infinity. The square-root error makes it holomorphic for Re s > 1/2 by the Mellin transform criterion. Partial summation gives `regular_eq` on Re s > 1. The identity theorem then gives Z(s) = s(c + (s−1) transform(s)) throughout the larger half-plane for any entire witness.

```lean
variable {D : ℕ}

theorem norm_remainder (h : Fundamental D) (s : ℝ) (hs : 1 ≤ s) :
    ‖remainder (coeffs D) (dedekindZeta_residue (K D)) s‖ ≤ errorCoeff D * Real.sqrt s

variable {f : ℕ → ℝ} {c B : ℝ} {s : ℂ}

theorem transform_bound (h : ∀ t : ℝ, 1 ≤ t → ‖remainder f c t‖ ≤ B * Real.sqrt t)
    (hs : 1/2 < s.re) : ‖transform f c s‖ ≤ B / (s.re - 1/2)

theorem continuation_eq (h : Fundamental D) (Z : ℂ → ℂ) (hd : Differentiable ℂ Z)
    (he : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta (K D) s)
    {s : ℂ} (hs : 1/2 < s.re) :
    Z s = regular (coeffs D) (dedekindZeta_residue (K D)) s
```

A preliminary estimate uses a logarithm on the disc of radius 49/100 centered at 1. The relative growth exponent is `height D = 8 + log D + log D / 2`. The Borel–Carathéodory estimate `disc_growth`, evaluated at 2/(9 · height D) from the center, combines with the norm-one ideal contribution in `zeta_ge_one` to give `residue_lower`, `class_lower` and `p521_class_gt_247`. The sharper proof uses a different center and controls the Taylor coefficients individually.

## 5. Euler logarithm · Track78Euler, Track78Positive

For Re s > 1, `wt_sum` regroups the absolutely convergent ideal sum by norm. The zero ideal has weight zero. Multiplication by a prime ideal P is injective, and `wt_mul` shows that deleting multiples of P multiplies the sifted sum by 1 − N(P)^(−s). The finite sieve tends to the unit-ideal contribution by dominated convergence. This proves `euler_limit` without postulating a zeta factorization.

Use z = 2 − s and U = {|z| < 1/2}. For P prime the local logarithm is the sum over j ≥ 1 of N(P)^(j(z−2))/j. Every derivative at zero has nonnegative real part. The majorant at level j is 2^(1−j) N(P)^(−3/2). The lemma `positive_tsum` passes to derivatives of locally uniform limits, first for a fixed prime and then over all primes. Exponentiation and the finite sieve identify the sum.

```lean
def PositiveSeries (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ ∀ n, 0 ≤ (iteratedDeriv n f 0).re

theorem positive_eLog (D : ℕ) : PositiveSeries (eLog D)

theorem exp_eLog (D : ℕ) (z : ℂ) (hz : z ∈ U) :
    cexp (eLog D z) = dedekindZeta (K D) (2-z)
```

## 6. One-sided coefficient estimates · Track78Caratheodory, Track78Taylor

ERH makes Z(2−z) zero-free for |z| < 3/2. The logarithm g given by `disc_log` satisfies Re g(0) ≥ 0. On U, exp(g − eLog) = 1 − z. Differentiation gives the pole contribution −(n−1)! in order n ≥ 1, regardless of the branch. Thus the real Taylor coefficients `taylorRe g n` are bounded below by −1/n for positive n.

For a closed disc of radius R and Re g ≤ M on its boundary, apply Cauchy’s formula to A = M − g. Pair the circle averages of z^(−n)A(z) and (z/R²)^n A(z). The second average vanishes for positive n. On the circle, the two multipliers are conjugates. The real part of their combined product with A is bounded by 2R^(−n) Re A. Its average is bounded by 2R^(−n) Re A(0). This proves `coefficient_lower` with the factor 2.

Take R = 149/100. Sum the first k positive-degree coefficients using the pole estimate and the remaining terms using the geometric estimate. The tail cost is 2M(100/149)^(k+1)/(1−100/149).

```lean
theorem initial_bound (D : ℕ) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g U)
    (he : ∀ z ∈ U, cexp (g z) = (1-z)*dedekindZeta (K D) (2-z)) (n : ℕ) :
    -((n:ℝ)+1)⁻¹ ≤ taylorRe g (n+1)

theorem taylor_lower (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball 0 (3/2)))
    (h0 : 0 ≤ (g 0).re) (M : ℝ)
    (hu : ∀ z ∈ sphere 0 (149/100), (g z).re ≤ M)
    (hl : ∀ n : ℕ, -((n:ℝ)+1)⁻¹ ≤ taylorRe g (n+1)) (k : ℕ) :
    -(harmonic k:ℝ) - tailCost M k ≤ (g 1).re
```

## 7. From ERH to the literal bound · Track78Cutoff, Track78Littlewood

If c > 1, the lower estimate on log c follows immediately. Otherwise the circle stays in Re s ≥ 51/100, so the transform bound and |s| ≤ 4, |s−1| ≤ 3 give Re g ≤ M = 10 + 3 log D / 2. Since Re g(1) = log c, the cutoff remains free.

```lean
variable {D : ℕ} (h : Fundamental D)
include h in
theorem residue_cutoff (erh : ExtendedRiemannHypothesis.Statement) (k : ℕ) :
    -(harmonic k:ℝ) - tailCost (height D + 2) k ≤ Real.log (dedekindZeta_residue (K D))
```

**Fixed cutoff.** For the P-521 value, M < 562. With k = 27, the harmonic number is below 3.9 and the tail below 0.1. Thus c > exp(−4) > 1/55. The inequalities exp(4)π < 174 and 174 · 2²⁵⁴ < √D suffice. The conductor-one theorem transfers this conclusion to every factorization in the crater statement.

```lean
theorem p521_log_bound (erh : ExtendedRiemannHypothesis.Statement) :
    -4 < Real.log (dedekindZeta_residue K521)

theorem p521_class_gt_254 (erh : ExtendedRiemannHypothesis.Statement) :
    2^254 < classNumber K521

theorem p521_crater_gt_254 (erh : ExtendedRiemannHypothesis.Statement)
    {D_K f : ℕ} (hfac : p521_cm_disc = D_K * f ^ 2) :
    2 ^ 254 < classNumber (K D_K)
```

**Variable cutoff.** Put u = max(5.7, log log D) and k = ⌊4.6u⌋. Then k ≥ 25. Monotonicity of the harmonic number minus log k, checked against k = 25, gives Hₖ ≤ log k + 0.62. The geometric tail is at most 0.1 because log(1.49) ≥ 0.398 and exp(14/3) > 100. Using exp(0.72) < 2.07 and 2.07 · 4.6 · π < 30 gives the claimed scale.

The next three generic theorems use `h : Fundamental D`.

```lean
variable {D : ℕ} (h : Fundamental D)
include h

theorem littlewood_residue (erh : ExtendedRiemannHypothesis.Statement) :
    1 < (207/100) * (46/10 * logScale D) * dedekindZeta_residue (K D)

theorem littlewood_class (erh : ExtendedRiemannHypothesis.Statement) :
    Real.sqrt D / (30 * logScale D) < (classNumber (K D) : ℝ)

theorem littlewood_class_large (erh : ExtendedRiemannHypothesis.Statement)
    (hD : 57/10 ≤ log (log D)) :
    Real.sqrt D / (30 * log (log D)) < (classNumber (K D) : ℝ)
```

At the literal discriminant, 5.7 ≤ log log D < 5.95 and 179 · 2²⁵⁴ < √D. This proves the same bit threshold from the general estimate.

```lean
theorem p521_littlewood (erh : ExtendedRiemannHypothesis.Statement) :
    (2:ℝ)^254 < Real.sqrt p521_cm_disc / (30 * log (log p521_cm_disc)) ∧
    Real.sqrt p521_cm_disc / (30 * log (log p521_cm_disc)) < (classNumber K521 : ℝ)
```

This establishes the class-number conclusion of the earlier abstract crater bound for the actual field under the stated ERH. There is no definition by cases on non-fundamental discriminants to force `ExplicitERHClassNumberLB 13 hClass`. The proof uses a Dedekind zeta argument directly. No character L-value equality is used or asserted as a Lean theorem.

## 8. Theorem 5.1 · Track78Rank

The determinant argument adapts the row expansion from `P/M48715.lean`. On an invertible binary minor of order k, the integer lift minus 2Z reduces to the same matrix modulo two. Its determinant is odd, so the absolute determinant of A + E is at least 2^(−k) for E = B/2 − A − Z. In the row-multilinear expansion a surviving term uses at most rank(A) rows of A. Bound each remaining row by ε = 1/(16k). The k! permutation bound and 2ᵏ choices of rows give

$$2^{-k} \le (1/8)^k (2^h 16k)^{\operatorname{rank}(A)}.$$

The inequality k < 2^(⌊log₂ k⌋+1) yields `odd_det_rank`. Select independent rows and then independent columns of the restricted matrix in `invertible_minor`. Restriction does not increase rational rank.

```lean
theorem modZ_rank {M k h : ℕ} (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (A : Matrix (Fin M) (Fin M) ℚ) (Z : Matrix (Fin M) (Fin M) ℤ)
    (hr : B.rank = k) (hk : 0 < k) (hA : ∀ i j, |A i j| ≤ 2 ^ h)
    (he : ∀ i j, |(1/2 : ℚ) * (B i j).val - A i j - Z i j| ≤ 1 / (16 * k)) :
    2 * k ≤ A.rank * (h + Nat.log 2 k + 5)
```

## 9. Theorem 5.2 · Track78Crossing, Track78Complexity

The word predicate tests x₀ = x₂ and x₁ = x₃. The first flattening is the identity, the second a column permutation of the identity, and the third an outer product of nonzero diagonal indicators. This works in particular for ℚ and ZMod 2.

```lean
variable (F : Type) [Field F] (N : ℕ)

theorem crossing_ranks :
    (cut01 F N).rank = 2 ^ (2 * N) ∧ (cut03 F N).rank = 2 ^ (2 * N) ∧
    (cut02 F N).rank = 1 ∧
    Nat.log 2 (min (cut01 F N).rank (cut03 F N).rank) - Nat.log 2 (cut02 F N).rank = 2 * N
```

The bit view packs four blocks through the same equivalence. By injectivity, `crossingBits_iff` identifies the function with equality of the two halves. The parity layer tests the 2N bit equalities, and a single unbounded conjunction gives depth two. The proof of `crossing_upper` compiles that conjunction to 2N−1 binary ANDs with affine wiring. It allows unrestricted reuse of existing wires.

On the cube supported on the first half only the origin contributes to the ANF coefficient. Its degree is therefore at least 2N. The general DAG degree bound from `LayerSliceMCFloor` and the constructed circuit give equality and optimality.

```lean
variable {N : ℕ}

theorem depth_two (x : Bits N) :
    crossingBits N x = true ↔ ∀ i : Fin (2*N), (parityGate i).eval x = true

theorem crossing_upper (hN : 1 ≤ N) :
    ∃ C : MCCircuit (4*N) 1, C.mcSize = 2*N - 1 ∧ ∀ x, C.eval x 0 = crossingBits N x

theorem crossing_coefficient (N : ℕ) :
    f2MonomialCoeff (crossingBits N) (firstHalf N) = 1

theorem exact_mc (hN : 1 ≤ N) :
    f2Degree (crossingBits N) = 2*N ∧
    IsLeast {m : ℕ | ∃ C : MCCircuit (4*N) 1, C.mcSize = m ∧
      ∀ x, C.eval x 0 = crossingBits N x} (2*N - 1)
```

## 10. Calibration and Non-Transfer (Stage 1 §§4.1–4.3) · Track78Calibration

**Tower.** The recursive definition follows `AbcInequalityRationals.lean`. The comparison follows by monotonicity from 1044 < 2¹⁵⁰. This checks the magnitude of the specified n = 5, ε = 1/6 constant even with radical one. It proves no ABC inequality.

```lean
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

theorem abc_vacuous : 2 ^ 1044 < (tower 3 150) ^ 36
```

**Sum-product.** The algebra map embeds the p-element field into the field with p² elements. Zero and one and closure under addition and multiplication give exact fold equalities. For a positive prefactor C and a > 1, choose a prime above both a prescribed threshold and (1/C)^(1/(a−1)). The separate saturation bound concerns the nonzero subset of the prime field.

```lean
variable (p : ℕ) [Fact p.Prime]

theorem subfield_obstruction (h : ℕ) (hh : 2 ≤ h) :
    Nat.card (GaloisField p 2) = p ^ 2 ∧ Nat.card (primeSubfield p) = p ∧
    Nat.card ↥(h • primeSubfield p) = p ∧ Nat.card ↥(primeSubfield p ^ h) = p

theorem exponent_fails (h : ℕ) (hh : 2 ≤ h) (a : ℝ) (ha : 1 < a) :
    max (Nat.card ↥(h • primeSubfield p) : ℝ) (Nat.card ↥(primeSubfield p ^ h) : ℝ) <
      (Nat.card (primeSubfield p) : ℝ) ^ a

theorem nonzero_saturation (h : ℕ) :
    let A := ({0}ᶜ : Set (ZMod p))
    Nat.card ↥(h • A) ≤ p ∧ Nat.card ↥(A ^ h) ≤ p

theorem no_uniform_exponent (h : ℕ) (hh : 2 ≤ h) (a C : ℝ) (ha : 1 < a)
    (hC : 0 < C) (N : ℕ) :
    ∃ q : ℕ, ∃ _ : Fact q.Prime, N ≤ q ∧
      max (Nat.card ↥(h • primeSubfield q) : ℝ) (Nat.card ↥(primeSubfield q ^ h) : ℝ) <
        C * (Nat.card (primeSubfield q) : ℝ) ^ a
```

**Scale count.** With b = B−1 the conservative count K is ⌊b/3⌋ − ⌊b/16⌋ − 2. Check B = 128 separately. From B = 129 onward, 48K ≥ 13B − 141 gives a quadratic lower bound with equality at 129. The hypothesis on q/N leaves enough slack to use 1/32 in the 1/896 coefficient. This isolates the arithmetic behind the change from denominator 400 to 133. Establishing a suitable prime by ERH or an explicit prime number theorem and the earlier circuit argument are separate steps.

```lean
theorem scale_bound (B : ℕ) (hB : 128 ≤ B) :
    (B : ℚ)^2 ≤ (1849/14) * ((scales B : ℚ) * ((B : ℚ) - 1) / 32 - 2)

theorem scale_equality :
    (129 : ℚ)^2 / ((scales 129 : ℚ) * 128 / 32 - 2) = 1849 / 14 ∧
    (1849 : ℚ) / 14 < 133 ∧ (133 : ℚ) < 150

theorem prime_gap_calibration (B : ℕ) (hB : 128 ≤ B) (N q : ℚ) (hN : 0 < N)
    (hgap : 1 - 1/100000 ≤ q / N) :
    (1/32 : ℚ)^2 * N^2 < q^2 / 896 ∧
    N * B^2 / 133 < N * ((scales B : ℚ) * ((B : ℚ) - 1) / 32 - 2)
```

## 11. Assembly

`track78_master_capstone` groups every public component theorem by source module with `type_of%`. The executable [audit](Audit.lean) inspects the compiled proof, checks each proof constant against a fixed manifest, and compares each conjunct with its theorem type using `Lean.Meta.isDefEq`. The [status report](TRACK78_LEAN_STATUS.md) records the complete dependency and verifier runs.
