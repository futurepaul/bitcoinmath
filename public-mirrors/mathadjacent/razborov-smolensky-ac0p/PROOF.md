# Razborov–Smolensky bounds for modular circuits

The package formalizes quantitative lower bounds for parity over circuits with odd-prime modular gates, and for MOD₃ and majority over circuits with XOR gates. It also proves bit-level results for carryless polynomial multiplication, binary addition, and binary integer multiplication. The circuit and arithmetic statements are in [Challenge.lean](Challenge.lean).

## Circuit model

An `AC0pCircuit q n` is a Boolean formula on `n` inputs with constants, negation, and unbounded fan-in AND, OR, and MOD_q. The modular gate returns true when its count of true inputs is nonzero modulo `q`. Size counts non-leaf gates, including negations. Depth counts layers of AND, OR, and MOD_q. `AC0pDAG q n` uses a topological list of gates with arbitrary reuse of earlier wires, so a shared gate contributes once to size. `AC0Circuit n` models formulas with AND, OR, and negation. [Circuit models](RazborovSmolenskyAC0p/CircuitModels.lean)

## Polynomial approximation and degree bounds

Over `ZMod p`, a MOD_p gate is the exact polynomial `(∑ xᵢ)^(p − 1)` on Boolean inputs by Fermat's theorem. An OR gate tests whether any of ℓ independent finite-field linear forms is nonzero. On a nonzero input, a fixed coordinate with nonzero value gives a bijection between each form's possible outputs, yielding a failure fraction of `1 / p^ℓ`. AND is treated by complementing the inputs and output.

Composing these gate polynomials bounds the degree by `((p − 1) * ℓ)^d` at depth `d`. For DAGs, the first erroneous gate in topological order has correct inputs. Counting these first errors gives the same union bound with each shared gate charged once. Double-counting seed and input pairs gives, for each finite input subset `T`, an approximating polynomial with at most `C.size * |T| / p^ℓ` errors on `T`. All counts are exact. [Polynomial approximation](RazborovSmolenskyAC0p/PolynomialApproximation.lean)

The converse bound controls how many inputs a low-degree polynomial can get right. In the two-point rank argument, square-free monomials initially span all functions on the agreement set by interpolation. On that set the polynomial identity for the target lets high-degree monomials be reduced to degree at most `n / 2 + D`, where `D` is the approximation degree budget. Dimension bounds the size of the agreement set by the number of monomials at these degrees. A central binomial estimate bounds the complementary tail below by one eighth of the cube under the stated degree condition.

For MOD₃, the proof lifts coefficients from `ZMod 2` to the explicit four-element field (in `PolynomialApproximation.lean`). It uses two restrictions to recover a third root of unity to the power of the input weight. The two-point argument on `{1, ω}` then yields the bound with constant 16. A separate three-point argument uses all three roots of unity for the weighted variant `mod3WeightedFn` on `2m` inputs (with constant 48), using cyclic exponent shifts and exact second and fourth moments. [Rank and tail estimates](RazborovSmolenskyAC0p/SmolenskyRank.lean)

## Boolean lower bounds

Combining the upper and lower bounds on error forces `p^ℓ ≤ 8 * C.size` for parity when `16 * (((p − 1) * ℓ)^C.depth)^2 ≤ n`, with `p` an odd prime and `n, ℓ ≥ 1`. This holds for formulas and arbitrary-fan-out DAGs. For MOD₃ on `n + 1` bits the corresponding inequality is `2^ℓ ≤ 16 * C.size` under `16 * (ℓ^C.depth)^2 ≤ n`.

An OR of intervals in Hamming weight recognizes weights divisible by three using threshold predicates and their negations, and a final NOT gate complements it to compute `mod3Fn`. Padding or fixing inputs turns majority into each threshold, giving the depth-2 overhead in the majority lower bound. The superpolynomial results use an exact natural-number comparison of exponential and polynomial growth for every fixed depth `d` and exponent `k`. The three headline asymptotic statements quantify over formula circuits. [Boolean proofs](RazborovSmolenskyAC0p/BooleanLowerBounds.lean)

## Arithmetic consequences

- The middle coefficient of carryless multiplication becomes parity when one factor is all ones. Every coefficient has a depth-at-most-2 circuit over XOR and AND with size at most `n + 1`.
- A carry into position `k` is an OR over earlier positions that generate a carry and propagate it through the intervening positions. Combining the carry and input bits gives an AND–OR–NOT circuit of depth at most 5 and size at most `16 * (n + 1)^2` for each output bit `k ≤ n`.
- For ordinary multiplication, space the retained input bits into blocks of width `t` and use a fixed multiplier with a 1 at the start of each block. Each coefficient of the resulting base-`2^t` product is at most the number of retained bits. With that number less than `2^t`, the middle block equals their population count. Its low bit is parity, and its high bit is majority when there are `2^t - 1` retained bits. The two restrictions yield the respective integer multiplication lower bounds, each for a selected output bit at every sufficiently large input width. [Arithmetic proofs](RazborovSmolenskyAC0p/Arithmetic.lean)

## Theorem index

| Lean declaration in `RazborovSmolenskyAC0p` | Result | Proof module |
|---|---|---|
| `ac0p_parity_exponential_lower_bound` | Quantitative parity bound for formulas | [BooleanLowerBounds](RazborovSmolenskyAC0p/BooleanLowerBounds.lean) |
| `ac0pDAG_parity_exponential_lower_bound` | Quantitative parity bound for DAGs | [BooleanLowerBounds](RazborovSmolenskyAC0p/BooleanLowerBounds.lean) |
| `parity_not_in_ac0p` | Superpolynomial parity separation for odd prime `p` | [BooleanLowerBounds](RazborovSmolenskyAC0p/BooleanLowerBounds.lean) |
| `ac0_2_mod3_exponential_lower_bound` | Quantitative MOD₃ bound under XOR gates | [BooleanLowerBounds](RazborovSmolenskyAC0p/BooleanLowerBounds.lean) |
| `mod3_not_in_ac0_2` | Superpolynomial MOD₃ separation | [BooleanLowerBounds](RazborovSmolenskyAC0p/BooleanLowerBounds.lean) |
| `ac0_2_maj_exponential_lower_bound` | Quantitative majority bound with depth-2 overhead | [BooleanLowerBounds](RazborovSmolenskyAC0p/BooleanLowerBounds.lean) |
| `maj_not_in_ac0_2` | Superpolynomial majority separation | [BooleanLowerBounds](RazborovSmolenskyAC0p/BooleanLowerBounds.lean) |
| `mul_n_not_in_ac0p` | Parity reduces to the middle carryless coefficient | [Arithmetic](RazborovSmolenskyAC0p/Arithmetic.lean) |
| `mul_n_in_ac0_2` | Depth-2 carryless coefficient circuit | [Arithmetic](RazborovSmolenskyAC0p/Arithmetic.lean) |
| `intAdd_in_ac0` | Explicit binary addition circuit per output bit | [Arithmetic](RazborovSmolenskyAC0p/Arithmetic.lean) |
| `intMul_not_in_ac0p` | Binary multiplication lower bound via parity | [Arithmetic](RazborovSmolenskyAC0p/Arithmetic.lean) |
| `intMul_not_in_ac0_2` | Binary multiplication lower bound via majority | [Arithmetic](RazborovSmolenskyAC0p/Arithmetic.lean) |

## Provenance and verification

The algebraic lower-bound method comes from Alexander Razborov and Roman Smolensky. The Lean proofs were developed by Paul Miller with AI assistance and ported from `RhoFloor/RazborovSmolenskyAC0pFloor.lean` and sketch 76. [Razborov, Mathematical Notes 41 (1987)](https://m.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=4883&wshow=paper), [Smolensky, STOC 1987](https://doi.org/10.1145/28395.28404)

Run `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build Challenge Solution Audit` on Linux. The audit compares the two independently elaborated interfaces and checks the transitive axioms of each headline proof against `propext`, `Classical.choice`, and `Quot.sound`.
