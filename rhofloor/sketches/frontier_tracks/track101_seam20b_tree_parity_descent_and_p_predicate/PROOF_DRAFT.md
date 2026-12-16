# Track 101 · Proof draft

## Statement and scope

Take the November compressor, original exact-batch bound, sort lifting and
uniform destinations in the forms discussed in [the frozen report](../../blueprints/seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md).
Its citations fix OpenAI/math revision `d8a83e95f2784780115951f4e26343f0de305676`.
The separate local retention argument also uses the Euclidean price and
ordinary-sum estimates. Only the Fourier upper ceiling uses the finite Fourier
upper theorem. Logarithms in exponents and charges are binary. Multiplying a
logarithmic slack by a fixed positive constant does not affect its use.

The fixed language in [Endpoint](../../../RhoFloor/Frontier/Track101Endpoint.lean)
accepts a filler, a bounded deterministic program check or a Fourier graph.
Let κ = 2^k and take a fixed positive block saving ν with 2ν < k.
Write e = ν/k and

    Q(n) = (log₂ n / log₂(2 log₂ n))^e.

For the charged size S of the conjunction of t independent copies the
target is

    ∀ A ≥ 0, ∃ c_A > 0, eventually in n, ∀ 1 ≤ t ≤ n^A,
        c_A t n Q(n) ≤ S(n,t).

This is `Charged`. In particular t = 1 is included. Arbitrary sharing among
the t copies is allowed. The public mode pin is uniform across all copies,
with the choice of mode determined by the reduction. A machine deciding the
language has no spectral input.

**What is formalized.** The machine and Fourier predicate are functions of
the input bits. The resource bounds count bounded transitions, complete tape
scans, table entries and field operations. The conditional size theorem is a
transfer of inequalities for a cost functional. [Transfer](../../../RhoFloor/Frontier/Track101Transfer.lean)
spells out all its premises. The cost interpretation, translation to trivalent
wiring, and realization of the bill by the November construction plus the
fixed-topology implementation below are paper arguments. No complexity-class
API, circuit compiler, or complete bit layout of the full compressor is
assumed to have been mechanized. The Lean theorem does not assert that a
particular physical circuit cost satisfies the input disjunction. In particular
the numerical `Raw` contract includes the existence of a cheap stack of
calls before substituting the alleged batch and the right to substitute a
full product. The cost hypotheses are stronger data than an abstract energy
estimate. This distinction matters when applying the theorem.

## 1. Counting and symmetric elimination

Give each job its own accepting-path type. On a short accepting computation
fix the unused suffix to zero. The tuple of paths projects to one sequential
success and parsing that success recovers all its components. The two maps in
`sequential` are inverse by reduction. Reducing counts modulo two commutes with
multiplication. The empty product contributes one, malformed inputs zero,
and a deterministic mode its truth bit. In particular two successes contribute
zero. Pinning a single successful tape would implement a different predicate.

For a fixed K use w = ceil(log₂ n) and G = min(n, floor(sqrt(w^K))).
For r ≤ n the guesses cost rG ≤ n² **for every n**. The clocked jobs cost at
most n²¹ steps on a guessed path, plus the polynomial interpreter and parse
overhead. Enumerating one job at a time costs at most n²¹ 2^(w^K) such
steps. The exact path identity in `parity_qp` equates the single machine
and the product computed by enumeration. This gives the parity and QP bounds
for the joined 18A language using the bounded interpreters of the paper.
At K = 2, `polynomial_two` and `word_cap` give 2^G ≤ 2n for n > 1.

[Schedule](../../../RhoFloor/Frontier/Track101Schedule.lean) works in the
coordinates Xᵥ = Kv and g = Kγ. All named variables below are scaled except
c and the word costs W, E, D, G, T. Here G in a ledger is the word exponent
pG. The displayed programming cap above has a different role. Multiplying
the strict inequalities by positive K gives `Ledger`. The lower bounds imply
positivity of b, z and a. The extra comparison with 1+b reduces to b+Dρ < K.
The switch s = 0 recovers (1), and s = 1 also requires

    2δ < b,   4b < z,   8b < a,   4cz < a.

Eliminate in the order σ, ρ, δ, b, z, a. The limits of ρ and δ are 1 and
1/2. Consequently the additional term 2sδ in the lower envelope of b tends
to s ≤ 1. The exact limits are

    H = max(1, W, E + 1/2),   d = 2H + D,
    Z = max(d, 4sH),          A = max(d+cZ, 4scZ, 8sH).

Necessity follows by multiplying by nonnegative coefficients. For sufficiency
choose σ = 1+t, ρ = 1+2t, δ = 1/2+t, then take each remaining lower envelope
plus t. All upper costs are continuous at t = 0. The intersection of their
strict neighborhoods on the positive half-line is nonempty. This proves both
directions without assigning an arbitrary fixed slack. For s = 0 the result is

    J = (1+3c)d+G,     I = (2+7c)d+T,
    K > max(20H, H+D, 4J, I/2),     J < g,     0 < 2g ≤ K.

For m = min(σ,ρ,2δ) the same lower inequalities imply g/m > J.
`open_infimum` takes g = J + ε/2 and an integer K above all the thresholds.
Since m > 1 it gives both open infima simultaneously. Dropping the strict
batch reserve at t = 1 leaves 2b > 2δ > 1, z > 2b and a > 2b+cz.
Thus g > 1+3c ≥ 4 even before word costs. K = 2 cannot satisfy this system.
This obstruction is about the proposed hardness proof.

**Correction to the sample.** With c = E = 1, W = D = G = T = 0, K = 160
and g = 80 take (σ,ρ,δ,b,z,a) = (1.01,1.02,0.51,1.6,6.5,26.5).
Then 4z = 26 < a, 4b = 6.4 < z, 2δ = 1.02 < b and a+2z = 39.5 < 40.
The limiting H is 1.5, giving Z = 6, A = 24 and sample J = 36.
Replacing H by 2 would give Z = 8, A = 32 and sample J = 48. Requiring
4 times that value below 160 would discard this strict witness.

Each descriptor follows its own position into a unique later tree.
A link stores metadata instead of a second subtree. Telescoping
2Pᵢ₊₁ ≤ Pᵢ gives Σ Pᵢ ≤ 2P₀, uniformly in depth. Summing the ancestors of
one root by level costs at most a constant times (1+ℓ) C^ℓ B times the word
factor for C ≥ κ. This removes the descriptor duplication factor. In the
improved ledger both a and z need only exceed d, and the record cost is
a+cz. The corresponding leading loss drops from (1+3c)d to (1+c)d.

## 2. Local geometry, packing and retention

[Metric](../../../RhoFloor/Frontier/Track101Metric.lean) takes the segment
inequalities at U and V, the midpoint quadrilateral inequality and the
triangle bound as explicit scalar consequences of CAT(0). With l = 2/(3−u²)
the two segment inequalities multiplied by l supply l(AU²+BV²).
The remaining four squares pay for CD²+MN². For X = AU, Y = BV, Z = MN,
the Cauchy remainder after multiplication by 3−u² is

    3(X−Y)² + (u(X+Y)−(3−u²)Z)².

It proves (3) with coefficients l(1−u), lu, 1−lu(1−u), 1 and price
H(u) = 3(4−u)/(2(3−u²)). Dividing by H(u) makes each group mass 4/3.
The exact gap is

    (H(u)−H*) (3−u²) = H* (u−(4−√13))²,     H* = 1 + √13/4.

The root is interior and unique. For the plane take s = 2√13−7, h = √3.
Place M,N at (±s,0), C,D at (0,±h) and reflect A to B as in §3.1.
`plane_edges` checks the four lengths up to reflection. Each square is
s²+h². The demand is (8+2√13)(s²+h²)/3. Dividing by the common square
and total mass 8/3 forces H*. A universal line inequality adds over the two
coordinates, so the plane witness applies already to a line test. At u = 2/5
the price is 135/71 and the group masses are (30,20,59,71)/135.

[Packing and cuts](../../../RhoFloor/Frontier/Track101Packing.lean) use
linear forms on f bits. There are 2^f−1 nonzero vectors. Testing a form on
a coordinate unit vector recovers that coordinate, so distinct vectors give
distinct forms. For two distinct nonzero forms find a seed with values
(1,0). Otherwise the second form would equal one wherever the first does,
and adding a fixed seed with first value one proves equality everywhere.
Interchanging forms gives (0,1). Translation by their appropriate linear
combination bijects any two joint fibers, including after displacing the
second argument. Summing all four cardinalities proves exact uniformity.
For d = 2^m ≥ 4, 2d < 2d+2 ≤ 4d forces f = m+2, K = d 2^f = 4d².
Outgoing thin and additional incoming charges sum to 3K/4.
Balancing β/(k+β) gives 0.0020776602 for β = log₂(32/31)/2, k = 11
and 0.0060422013 for β = log₂(2/H*)/2, k = 6. Lean proves the strict
comparison. These decimal evaluations belong to the independent replay.
Degree growth and refresh still matter in a repeated block.

After pinning the smaller open demand, restrict the other cut to its identity
minor of dimension 2^y. Matrix rank is subadditive by inclusion of ranges
in their sum. Choosing a term of maximal rank forces a nonzero term of rank
at least 2^y/J. Both layout bounds apply to this one term. On the protected
subcube the mark coordinates are zero, each selected source stays thick,
and the original side label survives all tags. For w protected bits each
history factors through the 2^Z assignments of its remaining shared bits.
Applying the cut theorem to these factorizations yields 2^w ≤ J 2^Z and
w ≤ floor(log₂ J)+Z. This is (8) for w = W₀ 2^(−a*). Construction of the
restricted identity and preservation of its sites are the combinatorial
inputs to this matrix statement.

[Retention](../../../RhoFloor/Frontier/Track101Retention.lean) applies before
regrouping. Index the price sum by surviving nonzero terms. For S = 3x²+y²
and H = 135/71 the four distances have numerators under square roots
225x²+4y², 169x²+9y² and twice 4x²+25y², each with divisor 10 outside
the root. The exact weighted squared sum is S/H. The upstream sum-price
inequality supplies a maximizing term with Σ vd ≥ S−D. Its energy is at most
(H+ε)S+E. Completing the square gives

    Σ (v−Hqd)²/q ≤ εS + E + 2HD.

Each group has mass 4/3, so Cauchy bounds its loss by the square root of
4/3 times that right side. `realized_groups` uses one maximizer for both
groups. A nonzero mapped entry has a realizing selector because a sum of
zero entries is zero. The assertion does not survive arbitrary later
regrouping without an additional argument.

The tangent at (2,5) uses upper denominators 31.623, 30.017 and 25.318.
A squared two-coordinate Cauchy inequality proves each support bound.
Their sum gives L > 0.972947(x+y). For ε = 10⁻⁸ the residual
E+2HD ≤ 10⁻⁸(x+y)² suffices for more than 97.2%. Homogeneity reduces
equal wires to (1,3), where 0.97470055 < L/4 < 0.97470056. At ε = 10⁻¹⁴
and normalized residual ≤ 10⁻¹³ the retained fraction exceeds 97.47%.
Both residual hypotheses hold eventually for the stated sublinear log
term count and bounded additive energy. At (2,5) the ratio lies strictly
between 0.973914 and 0.973915, ruling out that stronger uniform inference.

## 3. The descent

### Uneven loads

Regularize the original volume m by splitting loops, giving exterior legs
equality leaves and filling unused incidences with dummy arcs. Stack B copies
in each of LR lanes. There are d = BLR copies and P₀ of order mLR.
A common layout compares energies over the whole stack. R controls the
multiplicity of the unweighted skeleton. Widths and term choices may differ
between replicas.

In [Energy](../../../RhoFloor/Frontier/Track101Energy.lean) put r = 2^(−2ν).
With Pᵢ = P₀/κ^i and C bounding the initial and additive terms, set

    F = Cκ²/(rκ²−1).

The identity C+F/κ² = rF implies that the potential Lᵢ+FPᵢ² contracts by r.
This proves (9) with coefficient C+F. B ≥ 1 pays for the initial potential.
For an individual block each child argument and local field appears in a
bounded number of bounded-length lists. Squaring the bounded sums by Cauchy
and charging both ends gives the local input C(Pᵢ+Lᵢ/Pᵢ). After adjusting the
constant for one shift of height, `node_load` gives (10). The preimage count
and bounded incidence are properties of the fixed compressor.

Call a node heavy above a threshold G, absorbing the fixed small fraction
into G. Its exposed charge times G is at most its squared load. Geometric
summation of the levels uses κr > 1. If r^ℓ ≤ 1/q² then `tree_exposure`
gives, with D = Cκr/(κr−1),

    XG ≤ D P₀ B² κ^ℓ/q²,        X ≤ D P₀ B/q   when B κ^ℓ ≤ Gq.

This pays even for repeated appearances of a shared exposed bit. The
ordinary calculation first squares each root's height contribution, paying
κ^(ℓ−i) by Cauchy. The resulting squared bound is a constant times
P₀ B² κ^ℓ r^i. Apply the Euclidean triangle inequality across heights and
sum the geometric sequence of ratio sqrt(r). The result is a constant
times sqrt(P₀ κ^ℓ) B. The ordinary tail therefore uses B κ^ℓ q ≤ G.

For q = sqrt(w), κ^ℓ of order q^(k/ν), B of order q log(2w), the required
powers are k/(2ν) for tree checks and 1+k/(2ν) for ordinary checks.
`exponent` absorbs the remaining logarithm in any positive power slack.
When q = (w/log₂(2w))^(ν/k), `boundary_budget` applies to the unrounded
tree budget. Ceiling and fixed-factor rounding in κ^ℓ and B change the
constant in (11). Lowering the threshold to w increases the exposed bill
by the same constant, which is allowed. No equality case κr = 1 is used.

### Forest semantics and fixed capacity

Use one coordinate per genuine free bit. Shared bits have a single value
and repeated copies are forced by equality. Condition first on histories,
root arguments and the union of all heavy assignments. Removing the heavy
nodes partitions the remaining free coordinates into disjoint components.
Reordering those coordinates is the equivalence `split` in
[Forest](../../../RhoFloor/Frontier/Track101Forest.lean).
Dependent product types allow different numbers of free bits in different
components. The product-of-sums identity is valid over the prime field,
including empty products and a zero heavy coefficient. Only conditional
sums are multiplied. `matched_copy` prevents a second degree of freedom
at a doubly exposed edge. At a light node, `postorder` proves the local
recursion by summing child assignments at a fixed parent argument and
fixed local tuple. Induction uses singleton private tuples at empty leaves.
The finite replays include adjacent heavy nodes with one common edge.

For each pattern precompute just the unweighted skeleton. Its rows include
the fixed owners, slots, comparison order and leg identifiers. Select a
single pattern using energy sums with a canonical tie rule. A numerical
record is generated once per occurrence. Remote operands are paired with
their producers by names and ordinals. The fixed skeleton costs at most
(P₀/R) times a polynomial in w, including all 2^O(ℓ) patterns.
Choose R a sufficiently large power of two of polynomial size in w.
There are O(P₀) numerical records with O(log(2w)) bits per integer.
Final arc payloads cost O(P₀B/q) by the energy estimate. Rigid exterior
streams cost O(de). These charges are O_J(S₀) for S₀ = d(m/q+e), where
e in this expression counts the original exterior legs.

[Transport](../../../RhoFloor/Frontier/Track101Transport.lean) checks bin
boundaries in increasing host order. The only allowed next bin is determined
by the strict overflow test. Equality with capacity stays in the current
bin. `NextFit` alone permits oversized records and nonlast bins below half
capacity. For instance, loads 2 and 7 split at capacity 8. The separate
premise `half` of `bins_paid` requires 2·nextᵢ ≤ U at each boundary.
[Stage 1, lines 914–916](../../blueprints/seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L914-L916)
supplies it for large n because each full record costs o(n) bits and U is
a fixed positive fraction of n. Together with strict overflow this gives
2·usedᵢ > U. Summing over the c nonlast bins yields (c+1)U ≤ U+2S
when S bounds their total used charge. Canonical padding
and a forced empty tail extend the trace to a fixed pool. For replica
matching both the vector of lengths and the entire concatenation are
required. Left cancellation with equal prefix length recovers each replica,
including length zero. Sorting uses a total key with original index as the
final tie breaker. A sorted permutation exists and antisymmetry forces
a unique such list. Applying the length-lifting bound to a base of order
n/w words costs O_J(n+lw) for l words, within O_J(S₀).

In [Certificate](../../../RhoFloor/Frontier/Track101Certificate.lean)
`Valid` packages the host trace, matching replica data and the sorted row
list. A row in this lemma is a natural number encoding its full comparison
key and payload. The verified source row list is a parameter. Matching
arbitrary guessed skeletons to the actual compressor, validating all
local history calculations and bounding their bit encoding are obligations
of the stack implementation. `checked_contraction` assumes an injective
decoder and enough space for every valid record. Their combination with
`unique_certificate` proves that summing over codewords in the fixed pool
changes no coefficient. Then `heavy_exposure` returns the exact flat
contraction. The theorem permits zero contributions. It requires no
positivity of the number of successful assignment paths.

### Substitution and all polynomial batches

In [Descent](../../../RhoFloor/Frontier/Track101Descent.lean), N = tn,
E = dja and x is the old volume divided by ja. W is the trivalent charge,
H the call count times n before padding, and V the price paid per group.
The stack implementation and original batch reduction give the two parts
of `Raw`,

    W+H ≤ C E (x/q+1),
    E y ≤ W+bV    for every integer b with H ≤ bN.

The second line uses the full product on all exterior arguments, so
arbitrary feedback and cancellation are permitted. A group of constant-one
instances fills the last batch. Taking b = ceil(H/N) gives bN ≤ H+N,
also when H = 0. If V ≤ (1+εq)N, substitution and division by E yield (12),

    y ≤ C ((1/q+ε)x + 1+εq + (1+εq)N/E).

Take ε = 1/(8C). When q ≥ 8C and N ≤ E, the right side is at most
x/2 + q. Iteration from x₀ ≤ 2^L q gives xᵢ ≤ 2^(L−i)q+2q.
The old lower bound x_L > 3q therefore forces V > (1+q/(8C))N.
These comparisons hold for every proposed t-batch, without choosing an
order of evaluation of that batch.

For a fixed A start j₀ = n^(ceil A+2), so N ≤ j₀ even at the top of the
window. Take a ≥ (log₂ n)^b for bξ > 1 and bδ > ν/k.
An initial upper bound (log₂ n)^U is paid by
L = ceil(log₂((log₂ n)^U)). Since d is polylogarithmic, d^L is
2^O((log log n)²), hence eventually ≤ n². Thus j_L ≤ n^(ceil A+4).
`ExactInputs` records this last size condition explicitly. In the paper
implementation one keeps the intermediate volumes in the promised range
by using an optimal old network or falling back to the original polynomial
upper bound. The source's hardness and size ranges must apply simultaneously
to these networks, before choosing a bad batch. `source_window` proves that
the polynomial range lies below 2^(a^ξ). `hard_gap` gives 3Q(n) < a^δ.
`seed_cost`, `last_batch` and `from_original` now supply the contraction
hypotheses with q = Q(n). Integrality of a and replication costs can be
handled with slack in the constants. The Lean normalization is real.

## 4. Deterministic endpoint and the other branch

At w = ceil(log₂ n), a node with parent length b, children total c and
private length h has 2^b message entries and 2^(b+c+h) tuples.
The bound b+c+h ≤ w and 2^w ≤ 2n make both totals at most 2n² over at most
n nodes. `table_budget` includes a full scan of all stored payloads and
n²⁰ local steps per tuple. Widths and identifiers are checked as part of
the input. The postorder algorithm is a deterministic program pinned into
the checker. No sum of acceptance paths is needed as a language operation.

The concrete encoding reserves the first two bits for mode selection.
A leading one accepts. With leading zero, the second bit chooses a program
or a graph. A missing bit reads as false. The program area takes half the
remaining positions. The binary tape has two lists representing positions
on either side of the head, with the current cell first on the right.
Each row specifies a written bit, a movement and a unary next state in w
positions. State 2 starts, 0 rejects, 1 accepts. A short row rejects.
The interpreter latches either halt and accepts only state 1 after n¹⁰⁰
transitions. This accommodates any fixed finite state table at large n.
The fixed data allocation costs a constant factor in usable input length.
`tape_bound` bounds growth by two cells per transition and bounds the state
by w+2. `checker_bound` pays for scanning program, configuration and input at
each step. Fixed-format transition arithmetic is polynomial in the same
sizes. The bounds are a resource model, without a formal machine-to-machine
simulation theorem.

Take M = 9^h maximal with 4M ≤ n−2 for the graph branch. A too-short graph
input rejects. The h chosen here gives n−2 < 36M eventually. After adjusting
constants for the mode bits the destination estimate at scale n follows
from the same comparison at n−2. The normalized `Uniform` interface uses
4M ≤ n ≤ 36M. One can use the board chosen at length n there and absorb
the bounded ratio to the actual n−2 board in the constant d.
[Fourier](../../../RhoFloor/Frontier/Track101Fourier.lean) constructs a
character from the cyclic group of units of the four-element field.
The address group has cardinal 3^(2h) = 9^h. `address` proves the ternary
addresses distinct and in range. Two consecutive bits select a field
symbol via a fixed four-entry table. The finite choice of this table and
of the character is independent of n and can be hardwired. The graph test
uses at most M² transform terms and M equality tests, with polynomial
work per term. In Lean this graph is a mathematical function using finite
choice, without an extracted executable field implementation.

Changing variables gives LSₐ = DₐL. For a nonzero vector choose a nonzero
coordinate and translate the summation variable by its reciprocal in that
coordinate. The sum acquires a factor χ(1) ≠ 1 and must vanish. At zero
the sum equals one because M is odd in characteristic two. Summing against
the inverse character recovers every coordinate, proving injectivity.
Two graph relations and a diagonal multiplier therefore give exactly the
shift relation with a unique shared output. Every ordered pair of sites
determines a unique translation.

A charged Boolean circuit gives a trivalent graph by using gate truth
relations, equality trees, output pins and unary factors on unused bits.
Each input determines its internal values, so contracting the internal
variables gives the same truth tensor. This step and the shift construction
cost at most B(S+tn) for a fixed positive B. Under the uniform-destinations
alternative the price is at least d t M sqrt(log₂ M). The pad comparison
gives n sqrt(log₂ n) ≤ 72 M sqrt(log₂ M) once n ≥ 1296.
Since 0 < ν/k < 1/2, Q tends to infinity and eventually lies below
sqrt(log₂ n). In either branch the additive tn can be absorbed. This proves
the displayed charged conclusion under the stated disjunction. There is no
need to decide a spectral alternative or assume a multiplication exponent.

For the graph alone, the finite Fourier upper bound gives a linear circuit
of size C M (log₂ M)^(1/2+τ) for any fixed τ > 0. Constant-size field
operations, equality checks, replication and conjunction give the
`fourier_upper` charge, with the constant absorbing the chosen gate basis.
Separately, a destination test with q′ ≤ r ≤ n^A and r ≤ CDtn certifies
at most Ctn sqrt(A log₂ n) after division by D. This is the limitation of
that entropy calculation. It does not upper-bound arbitrary predicates.

## 5. Non-vacuity and reproduction

| Interface | Lean evidence |
|---|---|
| Tape, parity, local tables | `jobs_model`, `irregular_instance`, `interpreter_example`, `joined_modes` |
| Schedules | `sample_160`, `single_choice_model`, and a construction for arbitrary nonnegative costs in `open_infimum` |
| Geometry and ranks | `metric_model`, `plane_tight`, `mark_instance`, `seed_family`, `rank_model` |
| Price and group width | `price_model`, `realized_model`, `equal_slack`, `equal_wires`, `unequal_wires` |
| Layer and threshold estimates | `decay_model`, `load_model` with positive energy and a nonempty layer |
| Packing and streams | `packing_instance` including a rejected early break, `certificate_model` and the constructive unique extensions |
| Substitution | `descent_instance` has two rounds, a positive old bill and paid calls. `batch_model` works for every A |
| Full transfer | `original_model`, `uniform_model` and `endpoint_models` instantiate the two alternatives over all sufficiently large lengths |
| Finite applications | [Examples](../../../RhoFloor/Frontier/Track101Examples.lean) checks protected cuts, table sizes, lifting, layer and root charges, ceilings and a nonzero checked forest. The tree has 16 children and two heavy parents. The metric example applies `six_party` on ℝ with (C, D, M, N, A, B) = (0, 3, 1, −1, 2, −2), u = 2/5 and segment points U = 2/5, V = −2/5 |

The model costs are deliberately simple real functions. For example
`original_model` uses old normalized price 2(log₂ n)², a = (log₂ n)²,
ξ = δ = 1 and e = 1/3. This checks that the simultaneous asymptotic
hypotheses can hold. Interpreting those numbers as optimal circuit costs
would require independent evidence. The finite verifier uses its own
rational arithmetic, bit marks, fully expanded forests, enumerated
boundaries and four-symbol table. It never imports the frozen probe.
See [the status record](TRACK101_LEAN_STATUS.md) for the exact run.
