# Track 105 · Proof guide

[The statement catalogue](BRIEF.md) gives the kernel-facing contract.
The [paper](../../blueprints/seam_21a_highdeg_3n_influence_and_pcp_door/SEAM_REPORT.md)
and [probe](../../blueprints/seam_21a_highdeg_3n_influence_and_pcp_door/probe_seam21a.py)
are frozen. The two verifier clarifications below supersede ambiguous readings
of the paper's §5.1.

## What Lean checks

The capstone is a conjunction. It separates counting identities, operation
counts, bounds for conditional sampling, and the consequences of successful
constructions. Every component is proved in the library. Hypotheses visible
in the catalogue matter. In particular the finite estimates do not implement
a machine model, a random circuit compiler, or an oracle time hierarchy.
This guide describes how the finite results enter the paper argument.

## 1 · Exact counting

### Circuit and normalization

Use a finite binary vector space X and s trace bits. Each operand is a dual
row on their product plus a constant. Triangular dependence is expressed by
agreement of the gate products when all earlier trace entries agree. This
includes every topologically ordered affine-wired program. There is no
restriction on the fan-out of an earlier product.

* `trace_unique` successively fills a correct prefix. The final uniqueness
  proof uses induction on the gate index.
* `local_walsh` expands four times the correct-gate indicator. For the tuple
  (l,a,b), the support weight is 2 at 000, 1 at 1ab, and zero elsewhere.
  The phase is lz + aA + bB + ab. The coefficients, including the sign at
  111, are checked by reduction in the kernel.
* `phase_product`, `affine_factor` and `walsh_trace` expand the product
  and separate all affine constants, including the output constant.
  The homogeneous part is `rowSum`. The remaining exponent is `phaseSum`.
* `orthogonal` pairs a nonzero linear functional with a translating vector.
  The zero functional contributes the whole input and trace cardinality.
  Thus the factor on the graph side is 4^s, while the character side has
  |X| 2^s. Cancelling gives the integer identity in `exact_count` and
  `triangular_count`. With T the output sign sum, it reads

\[
  2^s T= |X|\sum_{t:\,\text{rowSum}(t)=0}
       (-1)^{\text{phaseSum}(t)}\prod_i \text{weight}(t_i).
\]

Dividing by |X| 2^s gives exactly the paper's mean.
`ones_recovery` gives the count (|X|−T)/2. If the dual is empty the sum
vanishes. No approximation of trace probabilities is involved.

### Two parameter spaces

`rawMap` synthesizes the raw operand span S. Its domain has dimension
2s, so `dual_dimension` gives kernel dimension 2s−r for r = dim S.
`raw_equation` evaluates the raw part at trace zero. Every element of a
nonempty raw fiber extends to exactly one l vector by `eliminate_trace`,
using the values on the trace units. `dual_size` translates this fiber
to the kernel and proves its cardinality is 2^(2s−r).

On the input side, `stable_trace` plugs a single operand coefficient into
the raw map. A translation annihilating S preserves both operands at any
fixed trace and hence the unique trace. Put the output constant and the
trace contribution into f. If the raw output row is outside S,
`outside_span` proves cancellation. Otherwise `primal_sum` decomposes X
into 2^r representatives times the annihilator of S with exact multiplicity.
Linear elimination constructs representatives in polynomial time per output.

### Support and recursion

Translating any nonempty 3-bit image by one of its elements turns affine
closure into XOR closure. `masks_checked` runs this test on all 256 masks.
The 51 images comprise eight points, 28 lines, fourteen planes and one cube.
`support_partition` holds even without an affine hypothesis. Its two terms
are the zero tuple and the l=1 slice. A fixed zero l requires both operands
zero. A fixed one l is automatic. On a line with variable l the l=0 point
is either the origin or excluded, as in `automatic_line`. These tests
can be repeated until no forced restriction remains.

For rank j at least two and variable l, rank-nullity gives codimension j
for the feasible zero child and one for the other child. Inconsistent
children contribute zero. Both children lose the variable tested l.
`branch_correct` proves a list recursion on actual feasible points,
with the factor of two on the zero branch. `recursive_count` instantiates
it with the full dual and the triangular circuit semantics. The executable
`branch_witness` checks the three products xy, (xy)y and ((xy)y)x,
including all sixteen free-frequency assignments. The numerator is four
and the sign sum is two. The list implementation is a finite specification
and enumerates points. The speed analysis applies to the implicit affine
subspace walk with automatic support left to the weighted terminal.

### Weighted terminal

For j ones on six ports, `six_port` and `port_weights` check the
even-parity identity for the product of w(0)=2 and w(1)=1. The four values
are 64, 16, 4, 1. `four_terms` splits each block into the even indicator,
the signed even indicator, all zeros, and all ones with coefficients
10, −6, 60, −15. `weighted_expansion` distributes the product into an
actual sum over functions from the blocks to four choices. The signed
exponent counts pairs of ones, hence is quadratic in affine ports.

Take the least positive l with 4l+2 ≥ m+1 for m positive. Each link uses
one port at either end, with complementary values. Of the 4l+2 remaining
ports use m forms, one endpoint and p=4l+1−m zeros. The block parities
in order determine the links and the last endpoint by `links_unique`.
Each link has product two. `chain_normalization` proves exact integer
division by 2^(l−1+p) w(b) **at each endpoint separately** before adding.
The forms are arbitrary functions here, allowing repetitions and dependencies.
For m=0 use the ordinary unweighted sum.

After the affine conditions of each expansion term have been solved,
`cross_elimination` sums both independent bits of ab+aU+bV+C. It gives
twice the sign of C+UV. `eliminate_pair` proves the fourfold reduction in
domain size and constancy of second differences of the residual. U and V
are affine. The update is to the coefficient table of a quadratic, with no
new circuit gate or feedback edge. A purely affine remainder uses
`orthogonal` and its constant sign.

### Cost

`terminal_charge` bounds the lesser of enumeration and both endpoints'
4^l expansions after division by a uniform factor eight. `terminal_bound`
then uses a=131/250, b=119/500 and a+2b=1. The potential exponent is
(262k+119m)/500. `integer_checks` proves three strict integer inequalities
of the form 10000^500 < z^500 2^d with (d,z) equal to (381,5897),
(643,4101), (905,2852). Consequently the fractions for each split sum
to less than one, since 5897+4101 and 5897+2852 are both below 10000.
`rank_fractions` proves both inequalities for real powers.
`split_bound` allows extra losses. `tree_bound` inducts on a finite
depth bound, including unary restrictions and terminal shortcuts.

The root has k=2s−r and m≤s. `choose_counter` compares 762r with 643s
using integers. `primal_dual` bounds the minimum exponent by 643s/762.
`ratio_window` checks 1.1850699 < 762/643 < 1.1850700 in the rationals.
`saving_clock` gives a fixed positive saving for each fixed smaller ratio.
The conclusion in the paper is deterministic exact single-output counting
in \(O^*(2^{643s/762})\). Polynomial overhead follows from depth-first
traversal, polynomial-depth restrictions, linear algebra and signed sums
of polynomial bit length. Lean checks the finite recurrences and identities.
The implementation of polynomial-time row reduction, the accounting of
bit operations and the polynomial-space simulation are paper steps.
Two separately counted outputs need not determine their correlation.

## 2 · Exact degree on all relevant flats

`exteriorRow` gives the alternating quadratic coefficient by contraction.
`exceptional_cap` grows independent first factors while charging the
intersection with each previous support. `wedge_seeding` bounds the number
of pairs landing in a low-dimensional current span by 2·2^t |V|.
This is a conditional estimate for the next pair. `specified_failures`
multiplies conditional bounds in index order. `failure_union` pays for
at most 2^w location sets in w trials. `batch_exponent` and `missed_level`
repeat this accounting for batches, avoiding a demand that every batch
succeed. `scales_bill` telescopes reciprocal squares from both ends of
the scale list, with the layer rounding charged explicitly.

`leading_coefficient` proves that disjoint leading supports survive
Boolean convolution. In a growth stage, the eligible source pivots P are
fixed by the preceding stage. The set U of pivots already obtained grows
during the stage. `frozen_source` proves monotonicity of deficiencies
under precisely this convention. Candidate extensions of one pivot may
overlap one another. `distinct_extensions`, `pivot_rank`, `low_rank_coset`,
`light_masks`, `pivot_growth` and `restricted_products` give the rank,
exceptional-mask and multiplicity estimates used in the two regimes.

On small scales use the triple readout and matrix factorization. On large
scales keep all 24 quadratic factors after selecting the high-degree mask.
`squared_bias` gives the conditional-square inequality. `tensor_image`
charges at most 48! orderings per union given an injective ordering code.
`biased_slice` extracts the fraction of biased slices. In arity d+2,
encode the basis with m² bits, at most v+1 unrestricted slices with
(v+1)m^(d+2) bits, and the remaining slices recursively.
`tensor_codes` solves this recurrence with the matrix base case.
`tensor_readout` applies normalized Fourier splitting to the dimension
and exceptional-code bounds with the m^23 term. It never replaces 24
factors by a matrix on the final two factors.

`all_flat_degree` is conditional on finite sampling data. Each test combines
a flat and a prescribed target. A low-degree output forces one specified
quotient value. After accounting for failed lists, the sum of the individual
point bounds must be strictly below the remaining pool size. This produces
one word of cost ≤(1+η)n with degree at least 2D+2 simultaneously.
The finite witness xy has odd weight and survives every parametrization of
the two-dimensional cube. The sampling distribution, choices of constants,
growth-stage rank hypotheses, tensor encodings and eventual union slack
for the paper scales remain inputs to this application. At the paper's
scales D is the integer part of δr/H. Restricting to the largest available
subflat gives order h/log²(2h) below the crossover and order √n above it.

## 3 · One adversary and the two slice languages

Use G + tuM + uP on m+2 bits. `carry` checks the mod-three compressor.
`trit_split` and `trit_odd` prove the parity of the residue indicator
by induction for every positive m, including the dependence on the target.
`full_adversary` sums over t,u to obtain odd weight regardless of G,P.
`combined_cost` charges the compressor and final products within (2+η)n.
To inherit the flat guarantee, project injectively on a subflat losing at
most two dimensions and include the corresponding affine products with
M,P among the targets for G. `projection_transfer` supplies the dimension
arithmetic. The enumeration of those affine targets is a paper step.

### Rank and a finite tail estimate

On a set T of correct rows, `lowSpace` is the span of squarefree
monomials on the row labels. For z distinct from zero and one,
`character_spanning` constructs each point mass by multiplying one-bit
separators and expanding. A nonvanishing diagonal B is allowed. For
n=2a+1, a partial character either uses at most a coordinates or is the
full character times an inverse character on at most a coordinates.
`multiply_low` charges the union of monomial supports. If A/B agrees
with the full character, every weighted column therefore lies in degree
a+e. `rational_agreement` bounds |T| by the sum of binomial coefficients
through a+e. A zero denominator disqualifies a row, even when A also
vanishes.

The proof of `binomial_tail` uses two neighboring blocks of e masses
above the half-cube cutoff. When 8e≤n, each consecutive ratio needed to
move a term e positions is at most exp(16e/n). The first block is bounded
by exp(16e²/n) times the second block. The latter lies entirely in the
error tail. By symmetry the tail is at least 2^n/(4 exp(16e²/n)).
`polynomial_error` treats larger e separately and gives √(cn log N)/8
in the window log 16 ≤ c log N ≤ n. Lean uses natural logs in this
estimate. `fixed_coins` double-counts errors of uniform finite tapes.
`randomized_rational` combines these results.

### Recovery and exclusion

Outside characteristic two, `odd_character_fit` clears denominators
in the XOR formula and `parity_degree` derives the bound for two reads.
In characteristic two work in a field containing a nontrivial cube root.
`marker_fit` cancels G and P, and `four_fit` interpolates the two
marker tests. `eight_reads` uses complementary off-information bits.
Their weights add to twice the information weight plus a constant.
`complementary_fit` multiplies the characters, cancels that constant
and squares. `combine_ratios` verifies each numerator and denominator
degree and nonvanishing condition. The conservative degree cost for the
eight rational reads is 16d. `common_direction_bound` gives
√(cn log N)/128 on the embedded odd-dimensional cube.

`direction_loss` allows three linear constraints and one dimension
of rounding. The paper chooses information coordinates and a marker for
the resulting embedding. The Lean recovery theorem takes the resulting
restricted models as inputs. `query_union` pays for all calls, with no
independence assumption. For error N^(-c), absorbing eight calls by
using exponent c/2 is valid once N^(c/2)≥8. With dimension of order N
this yields Ω_c(√(N log N)), and for h≥√N the same calculation on the
common direction yields Ω_c(√(h log N)). Extending the field and choosing
the information set are outside the finite model.

For 20A §5.2, `fair_masks`, `zero_test_degree` and `xor_union`
give the error S·2^(−j) and degree jd for the parity tests of violations.
A bound of order h^(1/2−γ) cannot meet the preceding lower bound.
For §5.3, `cube_parity` and `permutation_obstruction` rule out
degree below the slice width even after arbitrary permutations. The
argument uses total weight and applies to exact representations.

## 4 · Adaptive quadratic lookup

`compression_step` bounds the fraction of the projected bank in the
current compressed span by 2^(−t) when the bank has rank at least 2t
and the current rank is at most t. `compressed_bank` charges all missed
increments. `distance_union`, `changed_anchor`, `active_variation` and
`variation_rank` handle changed operand pairs and the loss from fixing
their differences. `unconditioned_activity` and `active_failure_bound`
charge the joint event of activity and no growth under the ordinary
exposure history. The global distance event supplies an activity count
in the bad outcomes. It is never imposed on the local probability space.

`endpoint_selector` and `endpoint_isolation` isolate one of two distinct
endpoints. `all_shifts` deduces the directional property from the
finite target cover and probability budget. Its shift v is any nonzero
vector, including vectors outside the direction W. The simultaneous
sampler estimates for these covers are conditional as in §2.

Growth masks use only the compressed bank and constants. On a fixed bank
fiber they are scalars, so `adaptive_layout` leaves a quadratic.
`lookup_count` expands the equality of the bank and its index with
characters. `residual_character` proves each inner phase is quadratic.
`paired_index` does the same for the product index space. There are
2^(2h) or 2^(4h) character sums by `lookup_cost` and binary duality.
`prefix_savings` is a finite subexponential estimate for h≤An/r+1
with growing r of order log n. The cubic xyz has the property at r=3
and a one-bit quadratic prefix xy. The independent seven-bit example
also tests shifts outside six-flat directions.

## 5 · Certificate scope and amplification

**P2, clause coverage.** The checker must verify **every PCP clause** for
the same proof. Each clause refutation may reference just the subset of
validated gate equations it needs. In `every_clause` the universal
quantifier over j precedes the choice of used gates. Evaluation of a
polynomial combination makes all gate terms zero. An all-false clause
would also annihilate the three literal terms and give 0=1. XOR and
variable multiplication preserve this certificate form. Checking the
derivation, the gate references and the budget is part of the verifier.
The semantic theorem by itself supplies no syntax checker.
`omitted_clause` gives the two clauses
(p ∨ p ∨ p) ∧ (¬p ∨ ¬p ∨ ¬p). Taking p true passes the first clause
alone, yet no p passes both. `tagged_verified` proves the certificate
and zero penalty for arbitrary g,z and the third false bit g+z.

**P3, aggregate threshold.** At every seed the all-false indicator is at
most the chosen false indicator. Sum with the actual nonnegative seed
masses over all clauses. The acceptance condition in `selector_sound` is

\[
 U=\sum_j\Pr[\text{selected literal of clause }j\text{ is false}] < 1/4.
\]

This excludes NO instances with penalty at least 1/2. In
`per_clause_failure` the three literals of clause j are false precisely
at seed j. For every L>4 each error is 1/L, below 1/4, and U=S=1.
The paper's cost for J selector leaves follows by applying the
single-output algorithm after affine substitution at each leaf.

`first_crossing` takes the least failing index, allowing later dips.
`total_scan` returns index zero if no failure occurs.
For actual prefix tables the empty table costs zero and toggling one
entry costs at most n−1 ANDs for its point indicator. Given these MC
bounds, `amplification_boundary` proves 3n < MC ≤ 4n−1 on hard lengths.
`direct_copies` gives 4kn−1 for the straightforward product of k copies.
Oracle access to the explicit table and the complexity-class closure
argument remain in the paper. This construction limits automatic
fixed-ratio amplification. It gives no unrestricted superlinear lower
bound and no general paired-influence algorithm.

## Provenance and finite checks

The finite wedge, support growth, character, rank, code, difference-degree
and random parity lemmas adapt the corresponding Track 102 proofs, including
material originating in Track 99. They are included locally so that the
new modules have no other repository dependencies. The kernel audit adapts
Tracks 97, 101 and 102. The verifier combines the Track 101 Python analysis
with the Track 102 Lean analysis and additional controls.

The independent numerical implementation uses explicit frequency point
sets, computes the trace indices from the operand frequencies, branches on
the resulting images, and groups chain expansions by their four-way tags.
It eliminates pairs using four sign evaluations on a translated basis.
Its exponential point representation is intended for checking small
inputs. All finite tests are deterministic and separate from the proofs.
