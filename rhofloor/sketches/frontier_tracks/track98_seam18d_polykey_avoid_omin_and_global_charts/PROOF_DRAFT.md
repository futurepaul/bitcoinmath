# Track 98 · Proof guide and hypothesis ledger

[The brief](BRIEF.md) records every public type. This guide separates the kernel arguments, the hypotheses needed to use them on the intended family and the finite witnesses. Section numbers below refer to the [frozen paper](../../blueprints/seam_18d_polykey_derandomization/SEAM_REPORT.md).

## 1. Matching compression and cost

### The circuit model

Track 67 supplies the binary field, cubes, cumulative programs, clean circuits and the two minima. A scalar signal is cheap at budget s when it belongs to the span after at most s new binary products. Free affine combinations include the constant one. Two-end separation says that every signal cheap from each end at the respective budgets is constant. The output-coordinate span already includes composition by the permutation.

The exact padded count of operand and readout bits is
$$
  b_N(s)=\sum_{i<s}2(N+i+1)+N+s+1=s(2N+s+1)+N+s+1.
$$
For positive N and s at least N, `enumeration` bounds b between s² and 7s² and A between s² and 15s². Set A equal to the sum of descriptions at s and N plus one. Set ℓ to the larger of 128A and 4096N². At field widths N/2 through 2N, `key_growth` gives explicit multiples 128 and 270336 of Ns⁴ for the free length (2A+3)ℓw. The shear count is charged against **20A triples**. Zeroing two entries does not make two more triples available. With at least two bits a fixed-point-free involution is even by its 2^(N−1) disjoint transpositions.

The two-list screen and the compression proof are distinct. The normalized two-step recurrence multiplier is 121/128, or 0.9453125. `rejection_recurrence` proves the resulting geometric bound given the one-step and two-step inequalities. Establishing the conditional crossing probabilities and transferring them to a particular sampler remain assumptions from the paper.

### Leaves, interpolation and packet lengths

`cheap_flat` proves both the degree bound and the existence of a monochromatic affine leaf through any point. At each gate restrict one affine operand to a constant, losing at most one dimension, then restrict the final affine output. Pulling the output program back through the involution gives `opposite_flats`. A common nonconstant signal assumes both binary values. Its opposite leaves are disjoint and each has dimension at least d when k=N−1−d and d<N.

For distinct controls, `projected_interpolation` lifts the prescribed projected values and uses a Lagrange polynomial of degree below the number of controls. For a surjective binary equation map with w input bits and r outputs, `completion` supplies a right inverse and a coordinate system on the kernel. Subtracting the selected right inverse from a key leaves w−r free bits. `distinct_pivots` proves independence when every equation has its own private column. Repeated controls before the first successful layer justify only a single chosen collision there. After success the pivot is the discarded mark, with differences taken against retained marks.

For the few-collision case, `gf_recovery` checks the two equations for F and G. Learning u before evaluating G at u is essential. The controls at the old left halves must remain distinct from the new ones. On opposite correct marks, `orient` recovers the order from the output of the test. The rank y choose 2 plus x for x<y indexes exactly the initial interval of length m choose 2 when y<m. `pair_width` bounds that interval within 2N−1 bits for m=2^N. There are unused codes. `pivot_restore` solves for the deleted coordinate of a correct nonzero parity.

The error-set count is strict for positive A. Multiply the partial sum by 64^(16A−⌊A/4⌋) and dominate by the full binomial expansion of 65^(16A). After taking fourth powers, use 65^64 < 2^8·64^63 and 4⌊A/4⌋ ≤ A. This avoids rounding a numerical entropy estimate.

### Interface to the raw implementation

`Priced n a L b` has two branches. Each branch counts headers, branch information and any rounding in the charged bits.

| Branch | Required decomposition | Consequence |
|---|---|---|
| Many collisions | cap·N ≥ 16A, record+1 ≤ N/4, header ≤ 2A, and raw + cap·⌊N/2⌋ = L | b + 2A ≤ L |
| Few collisions | lost ≤ cap ≤ A/4, err ≤ ⌊A/4⌋, extra ≤ 6A and raw + (marks−lost−err) = L | b + A ≤ L |

In the second branch marks counts **pairs** for the opposite test and single positions for the local test. The savings before extra data exceed 7A for pairs, and reach at least 16A−cap−⌊A/4⌋ for singletons. One can pad a shorter valid representation to the charged size. The sufficient inequalities allow conservative caps. The verifier uses the paper's actual ceiling cap and checks the header, index and record costs.

The boundary of `Replay` is explicit. For each key failing separation or local hardness the supplied raw reader must return that very key on an integer fitting one of the two decompositions. This requires a common reader and a lossless packet for every failure. Local equation lemmas alone do not prove this. Generation of the greedy transcript for the specific polynomial shears, the polynomial-time parser on malformed inputs, and the stronger error-tolerant tests of §3 are paper obligations. In particular, Lean proves the error-list size and the savings under the error budget, while the conclusion of `exact_coverage` concerns exact failures. A bare count of bad keys gives no efficient raw reader.

`compression` pads the raw integer to L−1 bits. `stretch_hole` proves the existence of a missing word for positive L. Given that word, `exact_coverage` proves separation and local hardness simultaneously. `history` applies the Track 67 two-ended prefix theorem to a minimizing clean computation. Two prefixes can meet in at most the one-dimensional constants. This forces historical dimension at least N+1+(N+s+k), whence Tclean ≥ N+s+k. For the vector bound `vector_cost` intersects the prefix at s with the complete output affine span inside a minimizing forward program. The prefix cannot saturate the whole history since the output span has dimension N+1>1. Thus MC ≥ s+N. `local_mask` identifies nonconstant parities by testing a unit vector, and `local_inputs` extends a d-input program using the supplied affine left inverse. The extension preserves the gate count by induction.

## 2. One minimum and the reverse reduction

`emit` replaces a prefix by its generated prefix and prepends the new bit to the retained suffix. A chain of length j from y is certified by a prefix x whose forward iteration with the suffix after j deletions returns y. This compressed witness determines all intermediate words. A full length chain contradicts missingness. If a longest shorter chain ends with a prefix in the one-step range, prepending its preimage extends the chain, also a contradiction.

The score is the lexicographic product of the primary order, reversed bounded length and the prefix order. `primary_minimum` selects the minimum among valid witnesses. Empty chains make the valid set nonempty for every primary value. Invalid candidates can be put after all valid ones by a validity flag. This step preserves the selected primary minimum. `order_wf` proves well-foundedness for well-founded factors. `from_doubling` uses explicit bijections to the two key widths to transport missingness, and concludes the bounds, sign and inverse identity for one permutation. Neither the validity test nor tie breaking uses the permutation query. `canonical` and `shared_minimum` verify the two orientations of the symmetric comparison game.

The class names in `placement` are predicates on bit languages. The hypotheses represent Li, arXiv 2310.17762 Theorem 1.1, for the single-valued avoidance route, Hirsch–Volkovich–Williams TR26-250 revision 2 for the minimum characterization, and Cai for the last containment. The uniform-order hypothesis places the minimum bit evaluator in OMIN. The proof transfers membership through OMIN = OL₂ᴾ ⊆ S₂ᵖ ⊆ ZPPᴺᴾ and also transports the separate Li output. Li's output need not equal the canonical key. The paper's uniform construction of the comparator and bit algorithms is required to instantiate the predicates.

`ascend` performs the binary tree reconstruction. A successful return realizes every addressed leaf, by induction on depth. A failed return gives a specific child pair outside the doubling range. The oracle must be sound both when it returns a preimage and when it reports failure. If a hard table were realized, a hardwired root and an address path would compute it. For an input description of length M, take N=M⁴. With depth at most c⌊log₂ M⌋ and M>2c, the address cost d(M²+M) is strictly below M^(4a) for a≥1. Constant factors can be included in c by increasing the depth charge.

`selector_equivalence` proves both directions for a family of instances. The predicates fpA and fpS stand for the available function classes. Forward closure compiles the avoiding circuit and packs a missing output. Reverse closure builds the restricted table, makes the preimage queries and resolves the first failed pair. Hypotheses specify the compiled range inclusion, the short-table lower bound from local hardness, the path simulation, and the conversion from missing doubled pairs. The chain lemma supplies the mathematical basis for that conversion. Interpreting these closures as FPᴺᴾ needs the uniformity and polynomial sizes in §4.2. No converse for global hardness alone is used.

For a polynomial-time selector, put N=2^⌊m/(3a)⌋. The padding lemma allows up to 2a⌊m/(3a)⌋+a variables for m≥3a. It sandwiches Nᵃ between 2^(⌊m/3⌋−a) and 2^⌊m/3⌋. `selector_E` transfers the lower bound assuming simulation in E, padding and restriction of circuits. For any fixed larger additive width constant, the application needs enough slack in m or an adjustment of the fixed exponent parameter.

For positive c and ε, `rr_window` chooses α strictly between 1/ε and (a−1)/c exactly when a>1+c/ε. This is a feasibility statement for the GGM cost and security scaling. The security, density and time hypotheses for a natural-proofs obstruction are separate. `support_density` bounds the support fraction among all scalar tables by 2^(−gap) when L+gap ≤ 2^N. Exhaustive description enumeration spends 2^Θ(s²) trials. Neither statement lower-bounds arbitrary recognition algorithms or rules out a deterministic selector.

## 3. Labels, sampling and the chart criterion

With 1024 blocks, absent 64 large blocks the total dimension is bounded by (63+0.04·1024)p. The limiting fraction after the prime-size allowance is 0.203046875 < 0.21. The product-size exponent is 0.039·33=1.287 > 1.03. At most 64·1024=65536 affine Frobenius factors are used per monomial. These checks and `block_count` isolate the required numerical slack.

`isolation` uses a slot for every factor and every demanded difference. An injection paying for the differences must be triangular. The weight 1/Dᵢ gives mass one per block. Any strict move of a demanded slot to a later block increases weight. Equal block counts therefore force every slot to stay in its original block, hence J=I. Extracting such an injection from the polynomial expansion is the paper's combinatorial step. `moore_test` uses Track 67's Moore independence result in one direction and Frobenius preservation of sums in the other. Adjoining one row now gives the exact binary span as the determinant kernel. `balanced` transfers character bounds to a frequency estimate. The affine-phase differencing, Bourgain bound and resulting exponentially small bias are inputs to this last step.

For nonzero distinct u,v the two-by-two determinant is uv(u+v). The pair map on the two coefficients is a bijection, giving the product law for independent uniform coefficients. A nonzero coefficient pair has at most one nonzero kernel vector. In binary coordinates the repair adds coordinate i times unit vector j. A kernel vector with coordinate i equal to one would put j in the old image. Otherwise the detecting coordinate forces it to vanish. `repair_radius` shows that a raw hit at radius w−1 remains a hit at w for positive w. The zero coefficient pair is an exceptional draw handled by identity.

`chart_miss` is the weighted variance estimate under explicit second-moment bounds. `independent_charts` applies the group bound once its joint failure estimate is supplied. `joint_syndrome` proves (J) pointwise in the matrix blocks. For a hit put ℓ=y+f(u) and z=Aℓu. Conversely set u=Aℓ⁻¹z and y=ℓ+f(u). The equivalence holds for any blocks, hence for every full-row-rank pair and each of the two required groups.

In `global_chart`, subtract the low-degree moments before and after transport. A changed edge of maximal grade contradicts its interpolation test. Every unassigned point follows a decreasing rank to the first return. Each assigned center has a monochromatic leaf hitting an unassigned point. Its return therefore shares the common value. Hitting by the full return set propagates that value everywhere. Applying the clean theorem gives 3N−2r−4. The rank and tests, both hits, and the cycle layout are hypotheses. The lemma does not generate the chart advice.

The real entropy proof scales rational arguments and bounds the log by the odd series with a geometric remainder. Endpoint signs and continuity give a root in [0.2270921952, 0.2270921953]. For b=⌈log₂(64N²)⌉, `log_grade` bounds 65536b by 524288⌈log₂ N⌉. `chart_rate` combines the leading coefficient with an explicit upper estimate w≤ρN+c·h and b≤8h. Taking h=⌈log₂ N⌉ gives logarithmic slack conditional on the ball estimate from §7.1.

### Corrected counterexample in §7.3

Use one index per distinct projected u. Write Yᵤ for its vertical fiber and Xᵤ for the indicator of f(u) in ℓ+Yᵤ. For a given u at most one y contributes, since translation is injective. Under a uniform value the mean is |Yᵤ|/q. Two distinct y values above a single u have mutually exclusive hit events. Multiplying their marginal probabilities would be wrong.

`grouped_independence` works on a finite set S of distinct unconditioned inputs. If every restriction to S has r preimages, the joint hit count is r times the product of the fiber sizes. Normalizing gives the product probability. Conditioning on the prescribed label over Z loses at most |Z| contributions by `conditioned_loss`. The paper's moment argument must use these grouped variables up to the remaining independence order. A singleton index still has centered mean zero, and higher powers cost at most the corresponding Bernoulli mean. The asymptotic moment tail and union bound remain paper estimates.

On the protected plane with y=0, forcing every possible ball hit to a label outside G prevents every matched hit. `conditioned_miss` proves this implication. `wrong_plane` computes the low bit of the cubic modulo X⁶+X+1 on (1,5,17,21) and gets (1,0,0,1). The two six-bit column maps hit only 21 and 17 respectively. Both hits have the wrong label. The independent verifier constructs the matrices from GF(8) divisions.

## 4. Proper flats and guarded compositions

`conjunction` builds a product of k nonempty affine tests with k−1 products. For two proper flats use N−m defining equations with satisfying value one on each side. Membership equivalence identifies the products. An inside point and an outside point prove nonconstancy. `transported` requires m<N, so the subtraction is exact even for a hyperplane. Natural dimensions enforce m≥0. The full cube has no outside point and is excluded explicitly.

The scaling map sends a multiplier a to the m vectors H(aβⱼ) of c bits. If cm<N its kernel has a nonzero multiplier, and linearity extends vanishing to the complete span. A power map sends aK into aᵉK. For a permutation on a finite field the equal cardinalities give equality. Conjugating a guard fixing that image fixes the inverse image. For N=3m and two independent centered checks the indicator costs 2m−1. Generic nonlinear changes of coordinates need not transport an affine flat.

The cubic derivative equality factors into a(x−y)(x−(y+a))=0 in characteristic two. A nonzero direction therefore has only the two expected preimages. Inversion fixes precisely zero and one, leaving 2^(N−1)−1 transpositions, odd for N≥2. Repair outside the subfield and the preservation of that subfield are checked independently at widths six and eight.

## 5. Non-vacuity and limits of the models

The following are concrete consistency checks. Parameters may vary between rows. They do not assert simultaneous realization of all asymptotic paper hypotheses at a tiny width.

| Interface | Witness |
|---|---|
| Arithmetic and pricing | `budget_witness` uses N=s=4096, cap=⌈16A/N⌉, d bounded by 32, field width N and record allowance 100. The Python replay evaluates the actual ceiling and header for 65 choices. Raw lengths can be chosen by subtracting the charged savings from L. For the recurrence take p₀=1 and every later term zero. |
| Interpolation and completion | Distinct nodes 0 and 1 over the binary field with identity projection work for either prescribed bit. Identity rows have private pivots. Coordinate projection onto the first r bits of a w-bit key is surjective for r≤w. |
| Exact coverage and local programs | `toy_replay` implements an eight-bit key space with translation by one at key zero and an explicit sixteen-point matching elsewhere. The reader always returns zero. This key actually fails, and key one misses. For the failing packet a=1, raw=0, marks=8, extra=0 and no loss or error. The small model uses abstract packet prices, s=0 and the full four-dimensional flat. Its a is independent of the eventual width formula. `toy_polar` gives every unit vector as a second difference. The identity chart gives an affine left inverse. The Python replay separately checks every seven-flat at N=8 and s=k=0 by augmented rank. |
| Minimum and tree | `conversion_model` uses the correct seven-to-eight-bit widths and a constant generator. Its first emitted suffix bit cannot be flipped by any seed. Select a one-element primary order with this missing output. `constant_generator` also gives a positive-length backward step. `reduction_model` instantiates both directions on a singleton instance set, Boolean node words, the four-bit matching family and a preimage oracle which sometimes fails. Both speed predicates contain all finite functions. A hard table is the constant true table with cost one in the specified finite cost model. |
| Class and asymptotic interfaces | On the finite Boolean example take all class predicates to contain every language, and a bit of the selected key as evaluator. All comparison and inclusion premises hold. The selector padding example m=12, a=1, d=8 has N=16. Local and padded cost 17 and true simulation propositions satisfy the finite implication. For the tree inequality M=256, a=1, c=8, d=64 work. For RR take ε=c=1, α=2 and a=4. For support take L=8, N=4 and gap=8. |
| Labels and charts | Choose all block dimensions p>0, the identity slot injection, and independent basis vectors for the Moore test. Uniform colors have zero bias. Over GF(16) all 256 coefficient pairs are checked. A binary projection deleting the final coordinate supplies both the detecting and outside indices for a rank-one repair. Taking all labels and radius M gives (J) for every full-row-rank pair. For the second moment take a singleton event of probability one and empty miss set. For the group estimate take good=1, miss=bad=0 and q=16N² with positive N. |
| Cycle and interpolation | The verifier uses N=8, r=6, k=0. H contains weights 0 and 1. X contains weights 5 and 6. Assign eight centers and order the remaining 76 before zero. Both H and the remaining set have affine rank eight, so they meet every hyperplane. Rank by distance to zero along the unassigned path. The support monomial for x has degree at most six, vanishes on H and isolates x among rows of no larger weight. The cycle has odd length 93. For the real price implication take h=1, N=8, T=8, b=0, r=w=6, c=6. |
| Grouping and exclusion | The verifier fixes one value and ranges independently over four more values of a four-element label set. All 64 joint pattern masses are checked. For `conditioned_miss` a constant function equal to a forbidden label on the protected set suffices. The balanced six-bit plane gives a separate nonconstant example. |
| Transport and composition | Identity on two bits and the equation x₀=1 give m=1, a proper transported hyperplane of cost zero. For scaling take the nine-bit field, the subfield of eight elements, m=3 and any two coordinate checks, so 6<9. A centered guard may transpose two points outside its fixed space. Identity and inversion preserve the subfield, and the field test verifies the APN derivative and parity repair. |

The algebraic leaf and log arguments, the edge-isolation proof and the variance estimate adapt earlier Bitcoinmath Track 94 work to this checkout. The audit and scope analysis follow Tracks 91 and 96. No later track is imported. The Python replays use the standard library and neither load nor execute the frozen probe.
