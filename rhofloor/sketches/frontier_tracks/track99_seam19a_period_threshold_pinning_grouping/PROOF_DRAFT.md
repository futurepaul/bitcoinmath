# Track 99 proof draft · Seam 19A

## Reading the result

The reference inputs are [the report](../../blueprints/seam_19a_adaptive_period_3n_influence/SEAM_REPORT.md)
and [the finite probe](../../blueprints/seam_19a_adaptive_period_3n_influence/probe_seam19a.py).
The [brief](BRIEF.md) gives the exact Lean statements. The umbrella is
[Track99.lean](../../../RhoFloor/Frontier/Track99.lean). All statements use the
ordinary kernel checker. The proof of the umbrella names every public theorem in
its module and declaration order.

Read a conditional count by fixing its experiment first. The pool is the set
of equally weighted descriptions, including the random seed when necessary.
Events can overlap. A count of m hits in a pool of size N gives probability
m/N. In particular a product of probability bounds requires either independent
choices or a fresh conditional estimate at each step. The Lean files keep
these inputs visible. This draft distinguishes the finite implications from
the arguments for supplying them over an unbounded sequence of widths.

## 1. From pairs of forms to an output obstruction

### 1.1. Alternating rows

In [Track99Wedge](../../../RhoFloor/Frontier/Track99Wedge.lean), the map
of b associated with a sends a functional φ to φ(a)b − φ(b)a.
Reading a second coordinate gives exactly the alternating pair coefficient of
the product of the two affine forms. This representation works without
choosing a basis. The diagonal vanishes. In characteristic two the minus sign
also equals a plus sign.

Fix U and t with dim U + binom(t,2) < t². Call a long if the inverse image
of U under its row map has dimension greater than t. This counts the line of
multiples of a directly. For nonzero a, contraction by a functional taking
value 1 on a shows that the kernel is precisely this line.

The proof of `exceptional_cap` builds a space S of first factors and a space
T inside U. At step i the dimensions satisfy

    dim S ≤ i
    i t ≤ dim T + binom(i,2).

The invariant also says that for every φ vanishing on S, contraction of
every element of T by φ belongs to S. Given a long a outside S, lift a dual
functional on V/S taking the class of a to one. If a ∧ b belongs to T,
then b − φ(b)a belongs to S. The old inverse image therefore has dimension
at most i+1. The new inverse image has dimension at least t+1. Quotient
rank-nullity gives at least t−i new dimensions. Adding the new rows preserves
the contraction invariant on S enlarged by a. Step t contradicts the budget.

There is consequently a space of dimension below t containing all long
vectors. Count all b for the exceptional first factors and at most 2^t for
each remaining first factor. The count in `wedge_seeding` is at most
2·2^t·2^r, giving 2^(t+1−r) after normalization. Taking
t = ceil(3√κ r)+2 gives the order in (1). The last choice of real parameters
and the union over all seed spaces belong to the paper's sampler analysis.

### 1.2. Echelon growth

[Track99Growth](../../../RhoFloor/Frontier/Track99Growth.lean) compares
squarefree terms by cardinality and then by the sum of powers of two.
A disjoint product attains the sum of the two degrees and the sum of the two
binary weights. Every other pair has strictly smaller degree or strictly
smaller binary weight at equal degree. The coefficient proof sums over the
two finite supports in the binary field. Only the leading pair contributes
to the leading union. There is no cancellation at that column.

For P3-01, the exact deficiency count is

    |{q ∈ Q | Disjoint p q ∧ p ∪ q ∉ U}| ≥ 2t.

Here U denotes the currently occupied pivot columns. Two different candidates
can share variables. They give distinct unions because deleting p recovers q.
Inclusion of the evolving pivot sets makes deficiencies decrease.

[Track99Periods](../../../RhoFloor/Frontier/Track99Periods.lean) proves
subadditivity for the rank of a difference by containment in the sum of the
two ranges. If every nonzero direction in W gives rank at least 2t, two masks
of rank below t cannot be in one coset. The map from light masks times W
to all masks by addition is injective, as proved in
[Track99Readout](../../../RhoFloor/Frontier/Track99Readout.lean).
One light mask per coset of size 2^(2t) and failure at most 2^(−t) on the
others give the sum 2^(−2t)+2^(−t). The supplied high-rank premise is where
one uses the 2t echelon rows of the report.

For the counting step encode a pair by its union and right member.
Disjointness recovers the left member by subtraction. With B denoting
the integer pivot budget corresponding to κr², retain a set of at least
half the M_j rows and at least k ≥ B/2 eligible right members for each.
Every union of size 2j+2 has at most binom(2j+2,2) right members. Thus

    M_j B ≤ 4 binom(2j+2,2) M_(j+1).

For a selector S first remove its fixed leading support. Count k first
members and k compatible second members. The right member now lies in
the power set of a 4J-element union. The count is at least k²/2^(4J).
[Track99Rank](../../../RhoFloor/Frontier/Track99Rank.lean) turns the echelon
coefficient conditions on the actual restricted row space into a dimension
bound. A proposed nonzero dependence has an index of maximum level among
its nonzero coefficients. Applying that coefficient functional forces the
coefficient to vanish. This proves (2) when k² ≥ 2^(4J) n^1.4. The input
functionals can be obtained by extension by zero on the selector's complement.
The probability that each stage supplies enough retained rows, the avoidance
conditions and the final choice of k are separate inputs.

### 1.3. Readout and all flats

[Track99Fourier](../../../RhoFloor/Frontier/Track99Fourier.lean) proves
binary character cancellation by translation and indicator inversion by a
separating dual functional. Summing one argument of a bilinear form kills
every row except the kernel. Rank-nullity makes the normalized bias
2^(−rank). There are at most 2^(2ht) matrices covered by h-by-t and t-by-h
factor pairs. The factorization cover is an explicit hypothesis.

The split in (3) uses a normalized dual sum. Exceptional terms are at most
one and all remaining terms are at most 2^(−ts). If the exceptional fraction
is at most 2^(2ht)/2^d, the point probability is at most

    2^(2ht)/2^d + 1/2^(ts).

For (6) use the averaged rank bias. Above 2/2^t the light-mask count
contradicts injectivity of the coset packing for a space of dimension at least
t+1. The resulting witness has rank below 2t. At a changed bit one of the
two endpoint selectors is one. The union in `triple_union` uses at most
2^(t+1) witnesses and the rank-2t count for each witness. Its bound is

    2^(t+1+4ht)/2^d + (2/2^t)^s.

These statements take the inverted sum and the exceptional-fiber estimates
as hypotheses. They do not assume independence between two final success
events. The paper conditions each readout on the other bank, then adds the
failure bounds.

[Track99Flats](../../../RhoFloor/Frontier/Track99Flats.lean) uses all offsets
and injective linear maps from r bits into n bits. The degree test says all
order-(D+1) differences vanish. The output obstruction is failure of this
test at D=2J on every parametrization. The circuit theorem takes an actual
gate realization for each seed, the (1+ε)n bill, a complete catalogue and a
point count m outside the seed and growth failure sets. If their sizes plus
the number of flats times the catalogue size times m are below the pool
size, an uncovered seed works everywhere. The three-bit example computes
(x₀x₁)x₂ with two products. Its parity is one on every parametrization
because every such map is a permutation. This discharges the finite
hypotheses for a genuine circuit. The general logarithmic-width sampler
and its entropy estimates are still needed for the asymptotic assertion.

## 2. Full-fiber summaries and the half-rate calculation

### 2.1. Exact lookup and circuits

A full lookup through a linear map A exists exactly when its kernel consists
of periods. In the reverse direction choose a preimage of each occupied
table address. All preimages agree by translation. A constant offset in an
address only relabels the table. The kernel of the stacked restriction is
the pullback to U of the intersection of the two kernels. Enlarging each to
its period space can only lower rank. The two quotient maps attain

    dim U − dim (U ∩ P_x ∩ P_(x+d)).

In [Track99Circuit](../../../RhoFloor/Frontier/Track99Circuit.lean),
indices 2i and 2i+1 read the two raw forms of gate i. Only products with
index below i enter its free affine combination. Index 2s reads the output
form. Strong induction proves equality of all products at two inputs agreeing
on the raw masks. Hence the word factors through a linear map of target
dimension 2s+1. Its kernel has dimension at least n−2s−1 and consists
simultaneously of periods of the word and all of its translated differences.

For a resistant word, take zero edits and W equal to the entire cube.
A positive fraction forces a good anchor and hence trivial global period.
Thus n ≤ 2s+1 for every feasible circuit. If c < 1/2, choose a length beyond
the eventual starting length and beyond 1/(1−2c). Such a rate is impossible.

The upper side of `circuit_infimum` has a separate sampler premise. For
every positive slack it asks for one loss and an eventual starting width.
At each later width there must be a finite pool of actual circuits within
budget, three failure sets whose counts sum to less than the pool size,
and resistance for descriptions outside all three failure sets.
One surviving seed witnesses the upper rate. If a lower bound were above
1/2, half that difference as slack would contradict it. This is the precise
conditional sense in which the infimum is 1/2. The integer equality case
is unrestricted. The one-bit input witness and the rounded numerical rate
example are finite and arithmetic consistency checks. They cannot discharge
the eventual sampler premise.

### 2.2. Triangular history, changes and moments

The block inverse subtracts the previous-block contribution after recovering
the prefix. Each nonzero change in a fresh pair leaves exactly two assignments
out of four for a specified product difference.
[Track99History](../../../RhoFloor/Frontier/Track99History.lean) proves
the bound 2^(−s) by induction along a cylinder with s active pairs.
Affine twists in one check pair give an absolute signed sum of two.
Independent check factors bounded by one half multiply to 2^(−k).

For late change, divide the next draw into the previous span and its
complement. The two masses are bounded by the prefix mass times
2^k/2^(θn) and 1/2^(an), respectively. Induction gives
(2^k/2^(θn)+1/2^(an))^k. The exponent parameters in these finite estimates
are integer counts. A completion depending on the anchor still belongs
to the union of the fixed-tail events. The proof counts all such events
before making the selection. Supplying the sparse-tail entropy bounds and
the conditional terms for the actual check bank remains an input.

For the undifferenced horizontal stack the relation variable has shape
Fin l → Fin r → ZMod 2. All l images are added in the same row space.
The union bound costs 2^(lr) times the largest candidate failure count.
Taking per-relation probability 2^(−νn) gives the stated bound.
The exposure step accounts for Tr lost dimensions under conditioning,
D₀r more under selection, and a current range of dimension at most Tr.
The failure bound is 2^(2Tr+D₀r)/2^B. A union over possible subsets of
failed active trials costs at most 2^n q^(hits−rank), with truncated
natural subtraction. Conditional failure estimates apply to each proposed
subset. No conditioning on the final set of active gates is needed.

[Track99Tensor](../../../RhoFloor/Frontier/Track99Tensor.lean) tracks the
absolute mass removed from the splitting tree. Along a chain, fractional
removal q bounds the remainder by (1−q)^steps. With b representing βn,
at most H·2^(Kb) heads and a floor of 2^(−(K+2)b) give at most
H·2^(−2b) discarded mass. The subexponential overhead H and head count
are explicit inputs. Combining the chain lengths across the full random
partition is outside this lemma.

For each column y different from the chosen nonzero x, quotient by the line
through y. Over the binary field x survives, so there is a dual functional
taking x to one and y to zero. Assign one slot to each column and fill
unused slots with functionals nonzero at x. The K-fold contraction is one
because only x survives. For a sign with both values present among at most
2^(K²) outcomes, absolute bias is at most 1−2/2^(K²). The twist bound allows
an absolute coefficient sum of 2^(K²d) for d bad draws. The direct-sum
sampling argument, the passage from contraction to nonconstancy for all
twists and the concentration step yielding (4) are not formalized here.

[Track99Moments](../../../RhoFloor/Frontier/Track99Moments.lean) covers
every even-multiplicity list of length 2k. Delete the first element and
a mate, then encode their common value and the mate's position. This gives
at most M^k times the product of the first k odd numbers. For signed
summands bounded by one on these words and by ε elsewhere the normalized
fourth and eighth moments are bounded by 3/M²+ε and 105/M⁴+ε.
With M = 2^(d−1), the untwisted union contributes 12/2^d, exactly 3/8
at d=5. Error at most 1/8 implies correlation at least 3/4. The eighth
moment inequality bounds the number of such correlations. A union over
directions and twists still needs the corresponding widths and error
bounds. Small truth-table uniformity and the odd-width restriction in the
report require separate Fourier estimates.

### 2.3. Edits and tilt

[Track99Threshold](../../../RhoFloor/Frontier/Track99Threshold.lean)
bounds weak cosets from an average of 98 percent and pairs good anchors
by intersection with a translate. Above 4/5 good anchors this leaves
more than 3/5 for any particular shift. One changed word bit contributes
to at most two derivative errors. Thus a derivative cost of
(3/5)·2^(−r) gives a word cost of (3/10)·2^(−r). The derivative cost
per tile is an input. In particular the choice of a different shift on
each coset does not affect this factor of two.

For the designated edge the XOR of the two slices of t f(y) equals f.
A nonzero last-coordinate map has kernel of codimension one. A period
preserving that bit restricts to a period on the upper copy. A period
swapping the halves forces the unedited upper copy to vanish. These
finite lemmas leave the quantitative good-coset counts under tilt and
the density hypothesis for point intersections to the construction.

## 3. Paired pinning and the explicit-leaf model

[Track99Pinning](../../../RhoFloor/Frontier/Track99Pinning.lean) considers
two inputs to a product with fixed changes α and β. For a pinned value c
the following expressions describe the entire branch.

| α | β | Query | AB | Difference |
|---|---|---|---|---|
| 0 | 0 | A | cB | 0 |
| 1 | 0 | B | cA | c |
| 0 | 1 | A | cB | c |
| 1 | 1 | A+B | (1+c)A | c+1 |

[Track99Tree](../../../RhoFloor/Frontier/Track99Tree.lean) works in binary
coordinates. Closure under x+y+z permits both affine cells and empty code
fibers. Affine restrictions preserve this operation. Translated inputs and
addition preserve the paired invariant. The wiring assumption requires each
new operand pair to have that invariant whenever earlier gate pairs do.
A split restricts every earlier wire and adjoins the next product with
constant difference. Induction gives codes below 2^s. Their image is also
bounded by the number of live points, giving at most 2^min(s,n) visited
cells. A fixed form has only one occupied branch.

The quadratic elimination proof evaluates the two-bit sign sum for every
U,V,C and obtains 2 times the sign of C+UV. Each nonconstant affine test
loses one dimension. A starting dimension at least r+d leaves dimension
at least r after at most d losses. Disjoint r-tiles needing one error each
charge at most 2^r points per error. Cells smaller than r+d cover at most
their count times 2^(r+d−1) points. Separate residuals can use the sum
of both budgets.

The leading-exponent theorem is a squeeze for two real exponents.
It needs upper bounds min(c,1) and padded lower estimates x−ε whenever
0<x<1 and (1+ε)x<c. If one exponent were smaller, choose x halfway
between it and min(c,1). Choose ε half the smaller of the two remaining
gaps. This contradicts the lower estimate. Deriving the padded estimates
for a worst-case circuit family still uses the report's asymptotic hard
instances. No saving beyond leading order at c=1 is decided.

Absolute coefficient mass at most B and pointwise error at most 1/(8B)
give total error at most 1/8. A true cost below 1/8 yields an estimate
below 1/4. A true cost at least 1/2 yields one above 1/4. This permits
rejection of unsupported guesses only under a separate completeness
guarantee for a supported word.

## 4. Affine grouping

In [Track99Cover](../../../RhoFloor/Frontier/Track99Cover.lean),
translating an affine agreement adds a first difference of the quadratic,
which is affine. Double counting (point,translate) pairs gives the exact
sum |S|·|A| of restricted intersections. For every nonempty S there is a
translate hitting at least the average. Consequently |S|/α_S is maximized
on the full cube and equals 2^m/α there. Every cover pays at least this
ratio. Greedily remove a translate meeting the average. For successive
positive remaining sizes s,t, the inequality ln(t/s) ≤ t/s−1 pays for
one step. The final step costs one. This proves the upper count
1 + ln(2^m)·2^m/α using induction on the remaining set.

[Track99Mixture](../../../RhoFloor/Frontier/Track99Mixture.lean) gives
each pair (z,d) a separate coordinate bijection on the same action set.
Its three bits are z·c, a·d and b·d. The two free row parts lie in an
additive copy H of d-perp. The third free component belongs to the column.
Five bit triples leave the state unchanged. In each remaining case at
least one free row enters with coefficient one, so translating a uniform
sum leaves it uniform. Summing the indicator of zero over all pairs
gives the conditional expectation with baseline B = number of pairs/|H|.
The proof allows dependence across pairs. Providing these charts for a
specific representation of the triples is an explicit interface.

[Track99Potential](../../../RhoFloor/Frontier/Track99Potential.lean)
uses B+(D−B)(5/8)^u as the forecast. Minimizing the next D never increases
this quantity. The proof constructs a list of actions by finite minimization.
The strict logarithmic margin follows from (8/5)^3 > 4. With 2s ≥ 3m,
2^m·(5/8)^s ≤ 1. Thus the initial forecast for (2^m−1)^2 pairs and
|H| = 2^(m−1) is strictly below 3·2^m. The rounded product count including
the dot product is at most 2.5m+1 and strictly below 3N at N=2m>0.

Expanding the match indicator against output characters and squaring each
quadratic sign sum gives a bound by the input size times the polar kernel
size. Affine twists change only the constant for each difference. In the
normalized agreement inequality the zero character contributes one.
Cauchy–Schwarz and D < 3·2^m yield α < 1+2√(2^m). Hence g ≥ √(2^m)/3.
The expansion, polar estimate, agreement inequality and count are separate
lemmas. Instantiating the entire chain for a generated vector circuit still
requires identifying the updates with its polar matrices and providing
the normalized character data.

For a direct product of polar maps the ranges form a product, so the ranks
add. The sum of the resulting character bounds factors even when a global
predictor uses cross-block coordinates. A check matrix with a right inverse
of weight at most one is surjective. Rank-nullity gives exactly 2^(h−r)
centers, and subtracting the designated error assigns every word to a center
at distance at most one. The independent replay builds the columns explicitly
through width eleven. The general selection of columns and affine interpolation
at the origin and basis vectors are inputs to applying this grouping method.

## 5. Non-vacuity and independent checks

[Track99Checks](../../../RhoFloor/Frontier/Track99Checks.lean) and
[Track99Witnesses](../../../RhoFloor/Frontier/Track99Witnesses.lean)
instantiate the central finite interfaces. Additional examples sit with
the proofs. Some witnesses deliberately isolate one interface, for example
a constant score for an inverted sum or a singleton alphabet for a moment.
They test consistency of the hypotheses at that step. They are insufficient
to certify the eventual joint hypotheses.

| Interface | Example in the kernel |
|---|---|
| Wedge, pivot multiplication and selection | Four coordinates, zero target space, t=2. Two disjoint degree-two supports give one degree-four column |
| Low rank and triple collision | Scalar multiplication on a two-dimensional space, then the zero bilinear family on a three-dimensional coefficient space |
| High degree | The cubic AND with all injective three-bit parametrizations and an exhaustive low-degree catalogue |
| Lookup and period | A coordinate lookup on three bits and the one-bit wirable identity on all direction spaces |
| History and exposures | Three fair prefix steps, two late draws, a full single-column stack and two charged active failures |
| Tensor and moments | Sixteen slots separating the three nonzero binary pairs. One positive and fifteen negative signs attain the bias cap at K=2 |
| Pinning and edits | Two translated coordinate wires, a two-tile assignment, and an edit removing the only one of the two-bit truth table of a one-variable word |
| Potential and cover | Three actions on nine pair states, a restricted singleton agreement, and the identity check matrix at h=r=1 |

The stdlib verifier reads the frozen inputs only to hash them. It generates
all six-bit subspaces by growing spans one vector at a time, enumerates all
cosets, and checks the three minima for every dimension. It computes four-bit
wedge entries by finite differences. It uses a separate random stream for the
Gauss and DAG checks. It splits lists of actual input points, evaluates the
terminal quadratic by eliminating a polar pair, and compares the result with
direct enumeration. Both terminal gates draw from the same helper prefix.
For the greedy construction it packs polar values into bit planes and
minimizes the number of jointly zero positions. The syndrome decoder computes
each syndrome directly from the set coordinates. See the [status record](TRACK99_LEAN_STATUS.md)
for commands, exact outputs and mutation checks.
