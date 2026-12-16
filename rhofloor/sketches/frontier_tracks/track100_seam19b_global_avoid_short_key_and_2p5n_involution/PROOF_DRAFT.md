# Track 100 proof notes

This track formalizes finite implications behind the [Seam 19B report](../../blueprints/seam_19b_global_dag_avoid_and_joint_charts/SEAM_REPORT.md).
The exact list of proved propositions is in [BRIEF.md](BRIEF.md). The prose uses
binary logarithms. In Track100Gram.lean, `empirical_rate` uses the natural
logarithm `Real.log` directly. Since ln M = (ln 2) log₂ M, changing bases
rescales the constant in the hypothesis and preserves the asymptotic rate.
Statements about running time, limiting regimes, and
assembly of the probability spaces below explain how to apply those finite
results. In particular, Lean does not postulate any new circuit lower bound.

## 1. Global truth tables

Fix the private description and padding bits. The remaining public bits
describe 2^w records of 2w bits. Use the indicator of injectivity of this list
as the same target for every description. Enumerating rows and comparing pairs
costs polynomial time in the length of the full table. If b = 2w·2^w and w is
maximal with b ≤ ℓ, then

    b ≤ ℓ < 2(1+1/w)b ≤ 4b.

The middle inequality in `maximal_width` is cross-multiplied with w positive.
In particular w grows on the order of log ℓ. This is the table interface.
For the distinct ordinary range-avoidance problem see [Range Avoidance and
Remote Point, ITCS 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2026.79).

A Boolean gate contributes the ternary relation t = op(a,b). For a topological
DAG, extending a partial assignment by its next gate preserves all earlier
equations. Two complete assignments agree inductively at every gate. Pinning
the output to one now gives either one satisfying assignment or none. Replacing
each fanout d by a binary equality tree needs max(d−1,0) copy nodes and uniquely
propagates the bit from its root. Sum the uses at receiving ports, counting
both inputs even if they agree. There are 2S+1 uses including the pin, plus at
most ℓ unused exterior legs. Thus 3S+ℓ+2 bounds the table count, and three
times that bounds incidences. The Lean model proves the gate trace and the
port bill. The conversion between this count and the volume convention is
the `compile` premise.

Use the [November 2026 list-distinctness hypothesis, Theorem 2.2](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex#L40-L55)
only on a specialization equal to the full target. In the units of
`global_avoid`, write its volume lower bound as bz with z = w^σ, absorbing
constant factors in C. Eventually z ≥ 8C. For S < ℓz/(8C), we have

    V ≤ C(S+ℓ) < ℓz/8 + Cℓ ≤ ℓz/4 < bz.

Equality on the complete table is impossible. This gives the advertised
threshold for a sufficiently small constant multiplying ℓ(log ℓ)^σ. The
example with a Boolean private key includes a large, exactly matching
specialization and a small, failing one. The volume premise is tested on
a genuine equality. Unrestricted affine wiring would invalidate this use
of the port count.

For Andreev's target use a binary selector tree with 2^a data leaves. At
each internal selector make two fresh b-leaf parity formulas to test the
address bit and its complement. The recurrence in `mux_budget` gives
2^a+2b(2^a−1) leaves. Its product with a is at most 3ℓ² for 2^a, ab, a ≤ ℓ.
This yields the full-basis O(ℓ²/log ℓ) construction for a of order log ℓ.

## 2. Pins and global measurements

A cut with a remaining inputs and k free pins costs 2^(a+k) possible seeds.
The joint pin and local-output table has 2^(k+b*) entries. Free pins give a
hole when a+k < m. With replay, only the actual trace is permitted, and n < m
suffices. `one_pin_onto` shows how a single free pin can instead fill a
stretch-one range. For the graph joining two variables read by one local
function, m+k scopes of size at most q₀ give twice the edge count at most
(m+k)q₀(q₀−1). Apply Turán to the complement. Clearing the independence number
from the denominator and rounding up gives the Caro–Wei numerical bound

    u = ⌈ n² / (n+(m+k)q₀(q₀−1)) ⌉.

For two independent affine operands x,y the exceptional value of
xy+ax+by+c is 1+ab+c. It forces x=1+b and y=1+a. There is no branch to
enumerate for this fiber. Each ordinary step consumes one seed and one
target dimension, each exceptional step two and one. A legal history of j
steps with e exceptional steps gives d=a+k−j−e and p−d=m−a−k+e. Thus e≥k
suffices at m=a+1. The ledger assumes availability of the indicated
independent forms at each step. A proper projected linear range has a
nonzero annihilator. Extending it by zero gives a dual word supported on
the tested coordinates, impossible below dual distance. Global masks can
therefore help even where every such row projection is full. The proof
does not infer such a code for arbitrary supplied DAGs.

## 3. Conditioning and the shortened 18D decoder

For the matching convention see the repository-relative
`rhofloor/sketches/blueprints/seam_17a_blind_perm_3n/SEAM_REPORT.md` and
`rhofloor/sketches/blueprints/seam_18d_polykey_derandomization/SEAM_REPORT.md`
on main. Write A = b_N(s)+b_N(N)+1 with b_N(s)=s(2N+s+1)+N+s+1,
d=⌈log(32A)⌉ and ℓ=max(128A,4096N²). There are T marked inputs,
with T=16A for the list test or T=2^d on a whole d-flat.

On a distinct-left W, expose G at the old controls, obtaining rᵢ.
When all rᵢ,rᵢ+e are distinct, F supplies fresh independent left halves
uᵢ. At distinct uᵢ outside the old set, G supplies the remaining fresh
values. These steps use independence of the indicated evaluations on
at most 2T controls. A uniform ordered transcript has mass 2^(−NT) on
the eligible paths. `path_mass` sums the disjoint key fibers under this
uniformity hypothesis.

Condition first on the inverse W output bit being zero at every mark.
For one pair the accepted set B has half of 2^(n_L+n_R) points. A fixed
left coordinate has at most 2^n_R partners. Hence

    Pr[U=u | (U,V)∈B] ≤ 2^(1−n_L).

The independent model conditioned on all T tests is a product of these
half sets. Exposing the other coordinates gives the same single-test bound
for equality with an old or a previously exposed left half. The union over
at most 2T² tests loses at most 4T²/2^n_L **within the conditioned space**.
Subtracting this error from 2^(−T) would give no useful lower bound.

Let W,G,E denote the distinct-left, fresh-control and conditionally eligible
fractions. The transcript premise in `rare_keys` is the aggregate mass
inequality WGE·2^L ≤ keys·2^T. The independent-evaluation and embedding
contracts of the original family enter here. For common error δ and
0<c≤1, the product (c−δ)(1−δ)² is at least c−3δ. Thus the original family
has at least **(1−o(1))2^(L−T)** zero-predictor failures. A subfamily with
distinct-left probability at least c and the same freshness has at least
**(c−o(1))2^(L−T)**. If δ≤c/6, take any fixed t with c·2^t≥2.
A decoder of stretch r covers at most 2^(L−r) keys, so r≤T+t=T+O_c(1).
For c=1 take t=1. With the original attained saving A, this sandwiches
the list optimum between A and 16A+1.

### The three descriptions

Take H=⌈64(d+1)⌉=64(d+1). Use H+1 alternating preliminary shears of
degree below 2H, starting and ending left, followed by G and F of degree
below ℓ. Use component zero of a fresh left-right-left triple for a left
update and component one for a right update. `schedule_embedding` maps
these positions injectively into 20A triples and `zero_fill` extends
arbitrary coefficients by zero. No two live layers share a triple.
Multiplying the slot count by the binary coefficient width Q gives
L′=Q(2ℓ+2H(H+1)). For N≤2Q, Q≤4N, N²≤A and H(H+1)≤A,
`short_scale` gives 128AN ≤ L′ ≤ 32776AN. Indeed 2ℓ≥256A and Q≥N/2.
This covers the full 17A tower range [N/2,2N]. At N=1,048,576 the
`short_witness` example takes Q=524,288 and obtains
L′=4,722,366,493,185,150,025,728.

* Stop after H preliminary collision records. For fixed controls each fresh
  victim gives an independent difference equation. At most 2H evaluations
  in that layer suffice. With early overhead ≤4N(d+1), the net is at least
  N(d+1), of order N log A.
* Otherwise transmit W literally. Set **H₀=⌈16A/N⌉**. When G and F together
  give at least H₀ additional records, transmit **only the first H₀ in
  layer order, stopping inside a layer when necessary**. Finish decoding
  G before interpreting F controls. `recordPrefix` takes after flattening.
  The example [[1],[2,3]] with cutoff two ends inside the second layer.
  The savings before syntax are ≥8A−H₀. Subtracting o(A) syntax gives
  (8−o(1))A. The minimum bound only needs syntax plus H₀ ≤ A.
* Otherwise retain the program header, loss and error lists and the
  surviving correct pairs. Saving one bit per unordered pair or correct
  masked output gives at least 7A bits before an overhead ≤5A.

The finite branch theorems take these syntax and survivor bounds explicitly.
They do not implement the entire parser or prove the 18D mark rules.
`pad_decoder` preserves coverage under a surjective removal of padding.
`decoder_consequence` applies coverage to a common hole. Its pair condition
excludes any nonconstant common signal cheap at both ends. Applying Track 67
to the clean circuit and its reverse gives N+s+(N−1−d) ≤ Tclean in the
intended regime. `transfer_example` supplies actual separated endpoints
via four disjoint swaps on the four-cube. The cross-moment matrix is
the identity, whereas every one-product input signal has zero linear
moments by the degree bound.

For the reverse reduction prescribe leaves whose first bits are the selected
hard table. A generating root would give the short address-path circuit.
The hard-target exclusion, layer projection of failures, and closure under
compilation and backward searches are explicit in `selector_equivalence`.
`backSearch` returns a root or the projected obstruction and its proof
uses induction on the number of layers. NP prefix queries implement the
preimage searches in the paper application. With polynomial-size unrolling
and polynomially many such queries this is the FP^NP equivalence. There is
no oracle-free inversion claim or formal machine-complexity model here.

## 4. Joint charts and obstructions

Write the syndrome as Cx+Dy=s. For a basis A indexed by λ=y+f(x), let z=Aλ x.
Substitution is reversible in characteristic two. Thus for each group G and
every required matrix and syndrome we need

    ∃ λ∈G, ∃ z of weight ≤w,
        C(Aλ⁻¹z) + D(λ+f(Aλ⁻¹z)) = s.                         (J)

`joint_syndrome` holds even without a rank premise. The same λ must be used
in both terms. For a fixed atom choose a d*-space mapped into the first d*
coordinates. The balance and light-word estimates in the paper give a spike
X ≥ 2^d*/(2q). Its nonnegative summand in the second moment alone gives

    mass ≤ 4q²·budget / 2^(2d*).

This is 2^(−2d*+o(N)) when q and the moment budget are subexponential.
`spike_atom` assumes the spike. A successful chart can itself create it.

### The cubic tower

For h=2·3^j and M=3h, use the two consecutive binary cyclotomics at
orders 3^(j+1) and 3^(j+2). Cubing 1+3^(j+1)a shows that the next cofactor
is still one modulo three. To prove that 2 has order 2·3^j, exclude division
of the candidate order by two by reduction modulo three, and division by
three by the exact cofactor. `tower_irreducible` applies the finite-field
cyclotomic factor degree theorem. The factorization

    (x^a−1)(x^(2a)+x^a+1) = x^(3a)−1

gives the two reduction terms. In the interleaved basis take X=θ³.
For fixed z, the plane H_z consists of (a,za,c). Two different slopes span
all three coordinates. Thus a nonzero character can vanish identically on
at most one plane. Translation by an element on which it is nonzero pairs
opposite signs on each remaining plane. For two independent uniform plane
coefficients this gives bias at most 1/choose(⌊h/8⌋,k), with
k=⌊(log M)/8⌋, for distinct equiprobable slopes.

Multiplication by θ+u takes (a,b,c) to (ua+Xc,a+ub,b+uc).
`cubic_onto` solves for c using X+u³ ≠ 0, then for b and a.
`plane_translate` writes any triple as a plane point plus the translate
of another. Together they give single-point surjectivity of the coefficient
map. Linearity and equal kernel fibers give the uniform raw marginal.
`noncube_example` supplies a field and a noncube. The pointwise statement
does not imply independence between different points of the flat.

The syndrome y₁−zy₀ is fixed under changes ua+u²b with both coefficients
in H_z. Thus it is common to the raw images on θ+U. In the interval
h/4≤s<h/2, overflow from an exponent i+j≥h with i<h/8 lands below the
window or above it after reduction. For the exponent support I of z the
surviving check is the parity of coordinate s of y₁ and coordinates s−i
of y₀ for i∈I. Pick a maximal disjoint family. Every unselected index is a
selected index plus a difference from I−I. `disjoint_rows` proves the
cover and hence the bound J≥|W|/(1+k²) for the integer window W.
Since h=2·3^j is 2 modulo 4, |W|=h/2−⌈h/4⌉=⌊h/4⌋. Thus
M=3h=12|W|+6. With the charge injection, `greedy_checks` gives
M≤12J(1+k²)+6, so J≥(M−6)/(12(1+k²)), still Ω(M/k²) for k≥1.
At h=18 the rows are 5 through 8. `tower_witness` checks the rounding
identity and applies the bound with M=54, four rows and four picks.

### Light syndromes and empirical bias

With π=(w+1)/M, the sign expectation of a parity of k+1 independent
Bernoulli bits is τ=(1−2π)^(k+1), by multiplication of expectations.
The uniform and Bernoulli means for each check are 1/2 and (1−τ)/2.
The threshold 1/2−τ/4 is a distance τ/4 from each. Center the checks,
negating for the lower tail. `check_tail` derives the bound
exp(−Jτ²/8) from independence, zero mean and range of width one by
Mathlib's bounded-variable sub-Gaussian inequality. A word of weight
≤w+1 has Bernoulli mass at least 2^(−M h₂(π)). `light_count` converts
the probability into a cardinality bound. Apply the uniform raw
marginals to the typical light words and charge an atypical common
syndrome only once. `light_union` gives the factor

    (1+2^(d*+M h₂(π)−M)) exp(−Jτ²/8).

For a finite counting example, `light_instance` uses all 2²⁴ Boolean
words and 16 disjoint singleton checks on their first 16 bits. With
π=6/24 and τ=1/2, typicality requires at least six positive checks.
A qualifying word of weight at most six therefore has exactly six ones
among those bits and zeros elsewhere. The six-element subsets counted
in Lean give 8,008 such words. The reciprocal mass of each is
4²⁴/3¹⁸ ≤ 2²⁰. Using this upper bound for the entropy factor, two points
and tail exp(−1/2), the example verifies the union bound and absorption
to exp(−1/4).

For the report's parameters the prefactor is polynomial, τ≥2^(−k−1)
eventually and Jτ² grows at least as M^(3/4)/log² M up to a constant.
`stretched_tail` absorbs the prefactor to give exp(−M^Ω(1)). Weight
above w+1 survives a one-bit repair. These applications use the
independent-check model, the entropy estimate and the repair property.
The choice of sparse slopes, joint probability space and asymptotic
sampling argument remain in the paper. The Lean implications do not
state an unconditional existence theorem for the infinite sequence of
repaired counterexample lists.

For the support obstruction let the D=2^(2M) unit vectors be the normalized
character evaluations on Q samples. Off-diagonal correlations have absolute
value at most ε. Group ordered j-tuples of sample positions by their
multisets and scale the monomial by the square root of its multiplicity.
`symmetric_features` proves the new inner products are j-th powers with
R=choose(Q+j−1,j) features. Cauchy–Schwarz on the diagonal and interchange
of finite sums give the Gram trace inequality. The diagonal contributes D,
and the squared off-diagonal terms sum to at most D²ε^(2j). Consequently

    D ≤ R(1+D ε^(2j)).

Under 2R≤D and 2R≤(8Q/j)^j, `tensor_bias` yields |ε|≥√(j/(8Q)).
For j log M≥cM with c positive, `empirical_rate` gives the stated
Ω(√(M/(Q log M))) scale. The choice of j and the binomial estimate for
Q of order M² are numerical hypotheses.

### Exact counting and degree twelve

The 3-CNF code has one odd-parity block per variable and one per clause.
The variable block is (1+x,x). Each clause block has coordinates only for
satisfying local assignments. Parity and total weight force one selected
entry per block. Marginal equations force the unique local tuple, including
when an index is repeated. `parsimonious` preserves each satisfying
assignment individually. Padding with w−c forced ones leaves no weight for
free bits. Fill the dimension with free coordinates and label bits.
The slope condition 2ρ₀<1 leaves room for the fixed encoding. Each label
selects exactly one graph coordinate. Thus the exact count on this
padded instance encodes #SAT. This argument concerns the exact count,
without a lower bound on approximate or differently organized searches.

For general invertible bases, the two numerical margins follow from

    46^25·2^28 < 100^25 < 70^25·2^13.

Taking logarithms gives 1+(5/4)log₂(.46)<−.40 and
1+(5/4)log₂(.70)>.35. In the paper these control the first family of bases
which avoids the special flat. The second family cuts radius-four balls
on it. The union T has size O(N⁶). For a fixed union S of other charts,
project evaluation vectors onto homogeneous degree eight. This can only
enlarge the closure. If the closure shatters a coordinate set of size a,
the assignments with exactly eight selected positions give an identity
minor of size choose(a,8). Hence choose(a,8)≤|S|. Sauer–Shelah gives a
sum of binomial coefficients through O(N^(3/4)), which is 2^o(N).

Condition on the other charts and union bound over individual uniform
ball positions. Under the resulting outside-span condition, separate a
point from all other groups by a linear functional on the features,
multiply by its within-group degree-four isolant, then sum the resulting
point indicators with the desired coefficients. `interpolate_union` proves
the interpolation and `degree_twelve` proves degree 8+4=12 and zero parity
sum on a 64-cube. This is the order-64 mixed difference after restriction
to the switch variables. Correct the original label to the same excluded
label on T. Every possible hit now fails the group condition by
`corrected_miss`. The successful random choices, within-ball isolants,
affine feature restrictions and prior balance estimate are inputs to
this application. It is a general-basis obstruction.

## 5. The directional polynomial and the clean bound

### Parameters and evaluation

Let r₀=3⌈log N⌉ and m=N−r₀−2. Choose the largest prime R with
(2R)^5≤m² and the least prime p≥⌈m/R⌉. Set

    t = ⌈√(2R)⌉,    H = t+⌈(R−1)/t⌉,
    q = ⌈p/t⌉,       B = q+4R,    k = Hp+(R−H)B+1.

The finite theorem uses prime R,p, odd p, m≤Rp, t positive, t≤H<R,
R−1≤t(H−t), B≤p and k≤m. The intended regime has strict B<p and k<m.
Pack binary inputs injectively into R blocks over K=GF(2^p). For i from
0 through R−1 let Dᵢ=4R−2−2i. With a(J) the index sum modulo R define

    P(x) = Σ_{|J|=t} x_{a(J)} Π_{i∈J} xᵢ^(2^Dᵢ−1),
    Dₘ(x) = Tr(P(x)).

Here P denotes the field polynomial. The final guarded permutation is
written P_N. To evaluate uniformly, pad by zero, choose a deterministic
binary field basis, and build a table C[s,a] initialized only at C[0,0]=1.
On visiting i, for decreasing s add xᵢ^(2^Dᵢ−1) C[s−1,a−i] to C[s,a].
Inductively the entry is the sum over subsets of the visited blocks of
size s and residue a. Multiply the final row by the respective spare
coordinates and sum. With repeated squaring and the elementary trace
this costs O(tR²+R²+p) field operations. Use trial division and
[Shoup's fixed-characteristic algorithm](https://www.shoup.net/papers/detirred.pdf)
for the field. The kernel proof uses the subset formula and finite field
existence. It does not extract a polynomial-time program or formalize
the basis-construction algorithm.

### Restricted sums and product span

The grid proof takes any H or more indices. Distribute R−1 extra units
over the exponents 0 through t−1, placing the larger shares last.
The resulting exponents are strictly increasing and below H by
R−1≤t(H−t). Translate all indices by −a/t. Over GF(R) multiply the
Vandermonde by (ΣXᵢ)^(R−1)−1. Its distinguished coefficient times
the product of the factorials eᵢ! is

    (R−1)! · Π_{i<j}(eⱼ−eᵢ).

This follows by expanding the determinant, applying the multinomial
coefficient formula and changing from falling factorials to the monic
power basis. No factor vanishes. The degree matches the exponent sum,
so the combinatorial Nullstellensatz supplies a nonzero evaluation.
The Vandermonde forces distinct indices and Fermat forces sum zero.
Translate back to obtain every residue. `restricted_sums` includes
this argument and `residue_blocks` transports it to the actual Fin R
indexing of the polynomial.

For nonzero binary subspaces A and B′ in K the product span has dimension
at least min(p,dim A+dim B′−1). The multiplicative stabilizer of a nonzero
proper A is a subalgebra. Prime extension degree rules out intermediate
subalgebras, and the whole field would force A=K. With b₀ nonzero in B′,
if dim B′>1 some c=a/b₀ has cB′ not contained in A. Otherwise all ratios
b/b₀ stabilize A. Replace A,B′ by A+cB′ and B′∩c⁻¹A. The sum of dimensions
is unchanged, the right dimension strictly decreases and stays positive,
and the product span only shrinks. This proves `prime_product_span` by
induction. Iteration gives `many_products`. A nonzero functional cannot
vanish on every pure product when these products span the field.

### Surviving derivative

Translate a nonempty ternary-closed flat by one of its points. This gives
a subspace of dimension at least k when its size is at least 2^k. Pick
a nonzero shifted block a. Freeze that block on the subspace, losing at
most p dimensions. Project the successive kernels of the earlier blocks
onto each new block, obtaining spaces Yᵢ. Rank-nullity telescopes because
the combined packing is injective. Yₐ has dimension zero. If fewer than
H blocks were rich, the total would be at most (H−1)p+(R−H)B, strictly
below k−p. The zero contribution at a matters in this estimate.
Choose t rich blocks I summing to a. Lifts from each Yᵢ vanish on
earlier blocks and on a.

Take Dᵢ increments for each i in I. Expand the sum over all Boolean
switch assignments. A term missing a switch cancels in pairs. In any
surviving term assign one distinct supplying factor to each switch.
A powered factor from block j can serve only i≤j. Its capacity is
1/Dⱼ. For a missing i in I outside J the original spare-factor test is

    (Dᵢ−1)(1/(Dᵢ−2)−1/Dᵢ) > 2/Dᵢ > 1/(2R).

The kernel also proves a direct weighted variant in `missing_weights`.
Raise all demands for this i to 1/(Dᵢ−2). Every possible powered
supplier is strictly later. The single spare has capacity at most
max(1/(2R),1/(Dᵢ−2)). Total demand increases by 2/(Dᵢ−2), more than
that spare. `switch_capacity` and `off_diagonal` remove all J≠I.
For J=I the spare is frozen, so every powered factor must supply exactly
one switch. The sum is a determinant in characteristic two. The block
triangular determinant splits into Moore determinants.

Fix Dᵢ−1 independent rows in each Yᵢ. Moore nonsingularity puts the
kernel of the variable first row inside their span. Its image has
dimension at least B−Dᵢ+1≥q+1. Prime-degree product span now makes
the products span K. The functional z↦Tr(hₐz) is nonzero since hₐ≠0
and the trace of one is one for odd p. Choose rows giving a nonzero
trace. Lifting them and taking the switch sum of the derivative gives
this trace by `full_mixed` and `derivative_sum`. A constant derivative
would give zero. `explicit_directional` concludes without assuming a
mixed-difference identity or a hard predicate.

### From one scalar to a clean permutation

Use the two-point restriction argument of Braulov et al. Split the program
after at most m−k products. A suffix of u products reads at most 2u
prefix contributions for the purpose of computing differences. If
u<⌈m/2⌉ two distinct inputs agree on them. Through these two points
choose one affine slice per prefix gate. Hold an unchanged operand fixed
or hold their XOR fixed if both changed. Every product becomes affine,
and each step retains at least half the points. On the final flat the
collision persists along the difference of the prescribed points. The
scalar derivative is constant there, contradicting directional hardness.
Thus the scalar cost is at least m−k+⌈m/2⌉.

Triple every bit of the binary code of the target output. Distinct headers
disagree in at least three places, so ignoring each guard's own target
cannot create an overlap. Use m data positions outside the header and
target and reserve one extra bit. The guard and data stay fixed under the
toggle. Flipping the spare and adding its previous value to the target
defines a square root of the toggle. The square is therefore even, and
toggling twice is identity. This holds on the entire cube.

Each nonzero output mask contains a coordinate whose guard gives an
affine section recovering the scalar up to an affine correction.
The output coordinate span of a permutation has dimension N. The last
N−1 products can add at most N−1 dimensions. A nonzero output combination
already lies in the earlier prefix. Restrict that history to its section.
The clean circuit model allows arbitrary cleaned scratch, and its history
contains a vector program of at most the charged length. Consequently

    Tclean(P_N) ≥ MC(P_N) ≥ N−1 + m−k+⌈m/2⌉.

In particular 5N≤2T+2k+3r₀+8. Bertrand's postulate gives R of order
m^(2/5), p of order m^(3/5), and H of order m^(1/5). The finite inequality
`fifths` gives k≤45x⁴ when R≤x², H≤4x, p≤8x³, B≤12x² and x≥1.
Taking x a sufficiently large constant times ⌈m^(1/5)⌉ gives the
5N/2−O(N^(4/5)) estimate. The eventual prime estimates and complexity
of the uniform enumeration are separate from the finite Lean theorem.

### Concrete certificate

For N=33,358,410 the tuple (r₀,m,R,p,t,H,B,k) is

    (75, 33358333, 509, 65537, 32, 48, 4085, 5028962).

The width test still holds at 510, which is composite, and fails at 511.
The pack is exact since 509·65537=m. Both primes, the grid room, the rich
threshold and all finite comparisons are checked in Lean. The factorial,
Vandermonde and denominator residues are 508, 50 and 440 respectively.
The denominator is coprime to 509 and 508·50 ≡ 104·440 modulo 509.
The scalar lower bound is 45,008,538. Adding 33,358,409 gives 78,366,947,
so 3T−7N≥1,591,971 or T−7N/3≥530,657.

`finite_polynomial` specializes the construction. As a cross-check,
`finite_clean` uses independent counting. A flat can be encoded by a
base point and m generators. For a nonzero shift take at least half its
points with pairwise disjoint shift pairs. A prescribed constant derivative
costs one bit per such pair. A union bound over all codes, shifts and
bits leaves a directional predicate, to which the same guard proof applies.
The two existentials need not choose the same permutation.

## 6. Evidence and boundaries

The witnesses cover both equality and failure at the volume interface,
a topological gate, a cut graph, exceptional and ordinary steps, full
row projection, half sets and uniform paths, nonunit distinct-left mass,
an explicit shortened budget, partial-layer truncation, successful and
failed search answers, separated endpoint programs, moment and tail
data, a noncube, symmetric features, a clause with a free variable,
interpolation, and small and large clean permutations. The numerical
examples test consistency of finite premises. They do not instantiate
all asymptotic assumptions on actual matching or chart families at once.

The independent Python replay uses trial division, direct arithmetic
and bitset counts. For N=10 it repairs rank by enumerating the image
and kernel, tests all 697,004 codimension-two affine flats per selected
group, and checks interpolation rank 372. Its source controls test both
live and shadowed names. File hashes bind the exact sources and documents.
The lexical scanners target these sources and their tested mutations.
Kernel reachability and type comparison supply a separate check on Lean.
