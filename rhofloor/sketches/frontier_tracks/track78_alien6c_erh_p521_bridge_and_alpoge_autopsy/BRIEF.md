# Track 78 · ERH, the P-521 class number, and the Alpöge–Claude complexity results

**Under Alpöge’s ERH statement alone, Mathlib’s class number of the P-521 imaginary quadratic field exceeds 2²⁵⁴.** The proof uses the actual Frobenius discriminant. It needs no assumed numerical class-number estimate or tower constant.

Import `RhoFloor.Frontier.Track78` and open `RhoFloor.Frontier.Track78`, `NumberField`, `Real`, and `RhoFloor.BitcoinPQShrincsVsP521Floor`. The main declarations have these signatures.

```lean
theorem p521_class_gt_254 (erh : ExtendedRiemannHypothesis.Statement) :
    2^254 < classNumber K521

theorem p521_crater_gt_254 (erh : ExtendedRiemannHypothesis.Statement)
    {D_K f : ℕ} (hfac : p521_cm_disc = D_K * f ^ 2) :
    2 ^ 254 < classNumber (K D_K)
```

## The analytic estimate

For squarefree D > 4 with D ≡ 3 modulo 4, the field `K D` has discriminant −D. Its signature is (0, 1), regulator is 1 and torsion order is 2. Mathlib’s class-number formula identifies the residue with π times the class number divided by √D. Under ERH the regularized continuation takes this value at 1.

The general estimate uses `logScale D = max (57/10) (log (log D))` with natural logarithms. Here `h` is a section parameter.

```lean
variable {D : ℕ} (h : Fundamental D)
include h in
theorem littlewood_class (erh : ExtendedRiemannHypothesis.Statement) :
    Real.sqrt D / (30 * logScale D) < (classNumber (K D) : ℝ)
```

At P-521 the maximum takes its second argument. The constant 30 suffices without rounding the class number.

```lean
theorem p521_littlewood (erh : ExtendedRiemannHypothesis.Statement) :
    (2:ℝ)^254 < Real.sqrt p521_cm_disc / (30 * log (log p521_cm_disc)) ∧
    Real.sqrt p521_cm_disc / (30 * log (log p521_cm_disc)) < (classNumber K521 : ℝ)
```

A second numerical route uses 27 terms of the Taylor series of the logarithm of the regularized zeta function around 2. It proves `p521_log_bound`, giving a log residue strictly greater than −4. Both routes use the ideal Euler product and an effective ideal-counting remainder. Neither requires an identification with a Dirichlet character L-function.

The older `XedniLiftingAndERHRigidity.p521_erh_unconditional_crater_gt_2_pow_254` assumes `ExplicitERHClassNumberLB 13 hClass` for an abstract function on **all** natural D > 16, including non-fundamental D. Track 78 proves the numerical conclusion directly on the genuine field in every factorization of this discriminant, using the earlier conductor-one certificate. It does not construct such an abstract function, prove the constant 13, prove ERH, or identify the class group with a graph of isogenies.

## Complexity and calibration

- **Approximate rank.** `modZ_rank` gives 2k ≤ rankℚ(A) · (h + ⌊log₂ k⌋ + 5) for a square binary matrix B of binary rank k > 0, rational matrix A with entry bound |Aᵢⱼ| ≤ 2ʰ (h natural), integer matrix Z, and entrywise approximation error |Bᵢⱼ/2 − Aᵢⱼ − Zᵢⱼ| ≤ 1/(16k).
- **Crossing tensor.** `crossing_ranks` gives ranks $2^{2N}, 2^{2N}, 1$ for cuts 01|23, 03|12, 02|13 over every field of type `Type`. The Boolean function has degree 2N and exact unrestricted multiplicative complexity 2N − 1 for N ≥ 1. The depth-two description uses unbounded conjunction. The gate count charges binary ANDs.
- **Sum-product.** `subfield_obstruction` and `no_uniform_exponent` rule out any uniform exponent above one with a positive prefactor on these extension fields, even with a size threshold.
- **Constants.** `abc_vacuous` compares 2¹⁰⁴⁴ with the 36th power of the specified tower at radical one. For `B ≥ 128`, the worst scale ratio is 1849/14, attained at B = 129, giving the denominator 133 in the scale calculation; `prime_gap_calibration` additionally assumes `N > 0` and `q/N ≥ 1 − 1/100000` as inputs. No prime distribution or circuit transfer theorem is assumed as a conclusion of this calculation.

[Proof and exact signatures](PROOF_DRAFT.md) · [Build, audit and independent verification](TRACK78_LEAN_STATUS.md)
