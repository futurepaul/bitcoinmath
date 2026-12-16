# Seam 26B proof draft

[Stage 1](../../blueprints/seam_26b_growing_nonneg_ratio_general_rational_and_infinite_ph_oracle/SEAM_REPORT.md)
fixes the promises, the graph cost and the oracle quantifiers. This track
partially formalizes those arguments. The [master](../../../RhoFloor/Frontier/Track120.lean)
is a conjunction of the [listed theorems](TRACK120_BRIEF.md). This draft
specifies how the different proofs fit together. The Python searches do
not supply proofs to Lean.

## Five inputs

A trivalent binary network of volume V pays once per vertex, internal
wire and input. A cut on k wires gives at most 2^k summands. For a
nonnegative realization each summand has rectangle support avoiding
specified zeros. For a single product, even signed or complex, the
support is a rectangle. The witnesses in `cuts5` rule out a product
at every singleton or pair split and a two-rectangle cover at every
pair split. Thus all five inputs lie in one component. The inequalities
v ≤ e+1 and 2e+5 ≤ 3v imply V ≥ 10. The signed tree realizes 0x1EE7788E
with value −1 at exactly 4, 8 and 31.

Remove scalar components, loops and parallel edges and absorb vertices
of arity at most two. For unit weights, threshold the resulting integer
tables after contraction. Counts cannot increase and the positive paths
survive, so specified counts zero and one are preserved. Two inputs
sharing a vertex would have a one-wire cut. In the reduced graph, five
sites and c centers satisfy 2e+5 = 3(5+c). Lean proves c even and
2V = 30+5c. Below volume 30 the only possibilities are 0, 2 and 4
centers. The same reasoning for the weight-two-or-three total table
uses the weaker symmetric promise at the lower bound. The upper
bounds realize the zero filling itself.

The kernels of the two 30-volume witnesses are two-site arms, with a
separate 2 by 2 support on either side of the middle wire. Ordinary
addition retains path multiplicities. The core and both grafts are
verified on each input. The nine-vertex witness for the symmetric
table uses twice the first site's weights and divides the final
integer count by two in the rationals. The independent verifier tests
every rectangle against all Cartesian products of subsets of four
elements before using it. Mask 2576 fails this test (P2-2).

### Which exclusions are formal?

* `encode_sites` uses the 24 stripes of Track 113. For any three sites,
  the fourth table on their two ends and the two remaining inputs must
  avoid every specified zero. Taking its largest legal support can
  only help cover specified ones. `chain_sound` and `no_chain` test
  all 30 layouts from Track 117 with both hole conventions. Only nine
  distinct asymmetric tests and one symmetric test need evaluation.
* After suppressing paths, a loop needs two sites by simplicity and
  would give a forbidden one-wire cut. A two-site arm gives the pair
  search. In its absence five occupied arms force four centers and
  one bare edge. Removing a star away from that edge leaves a cycle
  or sharing at a pair of boundary bits. These graph transformations
  and the enumerations leading to the residual evidence below are
  paper and Python steps.
* On the asymmetric promise, the frozen search finds 1,838 initial
  pairs, 346 survivors, 282 distinct residual tables and 40 reattached
  cases. The symmetric search has 399 initial cases, 23 survivors,
  17 residual tables and 192 reattachments. Single-path equations
  set the corresponding log rows to zero. The first obstruction
  forces a unit contribution in a multipath one. Two opposite labels
  instead give two strictly subunit positive values with product one.
  The remaining 24 symmetric cases give a one-sign combination of
  shifted monomial equations. `pair_exclusion` and `shifted_exclusion`
  prove these contradictions for arbitrary positive reals. They take
  the reduced equations as input. They do not validate a transcript
  of the Gaussian elimination or enumerate every residual topology.
* The asymmetric search tries 1,024,850 star cases and 23,148 distinct
  outside tables. No cycle survives. For the two sharing cases, columns
  1 and 6 force the two generators. Lean checks their decoding to
  0x6118 and 0x1861 and excludes every four-cycle ordering of both
  masks by the Track 113 packed test. For the symmetric unit case,
  all 136 surviving star choices have a required one with at least two
  positive integer paths. `star_exclusion` proves the resulting bound.

Thus `price_transfer` gives the exact prices 10 and 30, and 25 and 30,
for price sets with the stated witness membership and reductions.
The quotient is three. The map from arbitrary tensor graphs into
`Reduced`, particularly its pair and star evidence, remains outside
Lean. No growth assertion for this ratio follows.

## Four inputs and products

The sole hole of g = 0xB716 is 11. The cycle is computed in integer
coordinates in the basis 1,u for u = (√5−1)/2. Multiplication by u
takes (a,b) to (b,a−b). Lean checks the real embedding of powers,
all sixteen coefficient pairs, including u at the hole, and all
unit counts of the six-vertex upper bound. The product identities
multiply these values on the Cartesian promise. No equation at the
hole is used in the lower bound.

The rational lower bound uses a second search, in Lean, with a
different indexing convention from the frozen search. A cycle has
three cyclic orders up to reflection and rotation. In the order of
the four sites the masks are 0xB716, 0xD716 and 0x9F16 and the holes
are 11, 11 and 13. Each of the first three sites has eight support
bits. Flip the two end labels of the third site to minimize its
byte. Then minimize the second and first bytes in turn using their
remaining left wires. A change of wire labels also permutes all
weights on its two ends. This explains the normalization in
`RatCycle`. Its derivation from unordered graphs is a paper step.

For each assignment of the first three bytes the maximal legal
fourth site gives a necessary test. The packed normalized survivors
number 12, 4 and 12. `triple_catalog` verifies the lists. Two
independent four-bit slices enumerate the last site's exact support.
This gives 22, 6 and 24 cases, including both choices of support at
the hole. For 51 cases there are three singleton paths x,y,z and a
path t in a multipath one with the entries of xy and zt equal as
multisets. The insertion-sort permutation proof gives t = 1. Positivity
excludes the other paths. For order 1, triple 1469796, last byte 151,
the equations at 1,2,4,14,15 identify repeated path values at
8,9,10,12. After cancellation these read

    A+B = A+D = C+D = E+D = 1,   B = CE.

Thus C = E = A and A²+A = 1. A rational A ≥ 0 would make 2A+1 a
rational square root of five. This proves `no_rational_cycle` with
arbitrary positive rational weights on the support. The separate
rectangle enumeration counts eight orientations of each normal case,
giving 408 and 8. There is no assumed classification of weights in
the Lean cycle predicate.

### Correcting the incidence step (P2-1)

In a fully specified fooling submatrix both crosses are in the domain.
On a product take all pairs of witnesses. A differing coordinate kills
one cross and no coordinate introduces a hole. This is the reason
`fool_product` requires the stronger premise. Mixed sharing needs
four rectangles, a mixed three-site chain needs six or eight, and
four sites with each color occurring at most twice need at least
nine. The boundaries allow only two, four and eight, respectively.
For a pure triple pin all other copies to accepting words. The fourth
bit and the two ends form a rational fourth site, already excluded.

Suppose a center sees prefixes of lengths 2,2,1, written from the
center out. At most four sites can have the same color. If no color
occurs four times, remove a tip leaving every multiplicity at most
two. A color of multiplicity three must have a tip. Otherwise choose
a **majority tip on a double arm**. When the foreign site is inner,
choose the tip above it. When the foreign site is a double-arm tip,
shorten the other double arm. For a foreign singleton either double
arm works. This leaves lengths 2,1,1 and exposes the foreign site.
`five_colors` checks the alternatives after renaming the five
positions' colors into Fin 5. The all-equal exception is excluded
by four sites per copy.

Deleting the majority tip exposes a boundary wire. It leaves three
wires at the center. Deleting a foreign singleton then makes the
center bivalent. Deleting an outer foreign site on a double arm
instead leaves a bivalent site on that arm. Absorb it into the
center, preserving arity three. In the witness AA | AB | A, the
naive deletion of the singleton majority followed by B gives
AA | A | empty. The center retains three wires, including the wire
to the outside on the emptied arm. The remaining A next to the
removed B has degree two. The corrected choice gives A | A | A
after both removals. See `incidence_witness` and `afterForeign`.

On a singular nonzero slice divide through a positive pivot.
`rank_one` and `absorb_rank_one` factor the contribution. Otherwise
pin the foreign copy against a specified zero for the opposite
value. At fixed boundary and fourth input, if the outside is
positive in column w, the opposite slice has a positive entry in
that column. Its row must vanish on every promised majority input.
`rational_transfer` constructs one rational replacement working on
all of those inputs at once, including the case of a zero outside.

The graph splicing, choice of pins, and conversion of a high-incidence
center into the cycle or mixed-cut alternatives of `PowerPrice` are
paper steps. Lean sums the resulting incidence inequalities, giving
8t ≤ 4r for r centers. `power_minima` proves prices 12t and 17t
for the three price sets under the reductions, for arbitrary t.
It imposes no disjointness on the competing joint networks.

## Simultaneous cut and counting barriers

For one graph use one variable per entry, at most 8V. Products of d
output polynomials have degree at most dV. Their exponent vectors
lie in the box of side dV+1. On shattered cells Boolean pattern
indicators evaluate to the identity. Factoring this matrix through
the box gives 2^d ≤ (dV+1)^k. If a set is larger than the shattering
dimension, choose a missing pattern and multiply the differences
from its opposite bits. The product vanishes. `missing_pattern`
isolates the top squarefree monomial with coefficient one. Repeating
the reduction gives a spanning family of degree at most dV. The
matrix rank bound, indicator evaluation and single reduction are
formal. Forming the coefficient maps, iterating the reduction for
the full class, counting graph descriptions and the asymptotic
2^O(V log(V+2)) bound are on paper.

Six checks per symbol give at most 3j neighbors for a kernel support
of size j. Lean bounds the two binomial factors times (3j/n)^(6j)
by (54 exp(1)^4 (j/n)^2)^j and sums the small-support tail once
the base is at most a quarter. The kernel, sparse trivalent trace
construction and XOR augmentation use the argument of §4.2 and
Track 117's pair design and common-component results. They are not
assembled into a graph in Lean.

**P3-2.** Normalize only positive-mass fibers. With mass M > 0 use
weights mass(x)/M and multiply the product of conditional marginals
by M. Track 117's conditional product lemma applies when all but
one component are fixed. When M = 0, nonnegativity forces every
summand to vanish and the fiber contributes zero. `fiber_product`
proves both branches. This permits one common law at simultaneous
cuts. It does not implement that law by a product of local tables.

## Unit simulation

For each enabled incidence row keep its log sum in a small interval
or below the negligible-weight cutoff. The true vector is feasible.
Track 113's nearest-point and active-direction results give the
Gram projection on a basis of tight normals. `nearest_advice`
assumes the basis and its nonsingularity. For a cleared integral
system of size n and entries bounded by 2^b, `cramer_advice` bounds
both denominator and numerators by 2^(n²+bn). The number of rows
in the original system never enters this bound. Natural-log errors
contract on the nonpositive half-line. The simultaneous estimate
lemma takes the clipped interval and rounding bounds as premises.
The choice and encoding of a tight basis, denominator clearing, and
the polynomial-size dyadic exponential circuit of §5.1 are on paper.

Write δ(i) = 2^(-(h+5)i), L = δ(B) and ε = L/2^(h+10).
The formal selection argument works with finite sets of enabled
paths. A passing set S is nonempty, has size at most B and every
member has estimate at least L/2 and at least twice the estimated
deficit. Summing the errors bounds the total error by L/16.
Consequently every omitted estimate is strictly below every
included estimate. The verifier can sort by decreasing estimate
with a fixed increasing index to break ties. Among passing sets,
the first is exactly the one with no earlier passing prefix inside
its own guess. `strict_gap`, `first_passage` and `local_first_iff`
establish this without giving the verifier the omitted paths.

If no set passes, extend a top set by a maximum of its complement.
A failed test at length i forces remaining estimated mass above
δ(i)/4, giving the next lower bound δ(i+1). At the length of the
promised true prefix, top-sum domination and the order-statistic
bound force passage. For polynomial ambiguity take the whole
enabled set. `ambiguity_unit` sums the zero-one certificate predicate
to exactly one. On a zero input there are no enabled positive paths.
Unique padding, selector and comparator circuits and compilation
to unit gates are paper constructions. `unit_budget` transfers
the gate bound to a volume bound. No part needs a coefficient-span
hypothesis. This does not settle unrestricted polynomial simulation.

## Coded oracle

Fix D ≥ 2. A row has length 1+l+l^D and its rule can see rows of
length at most l. The recursive definition decreases the description
length. `unique_witness` gives one address iff the rule is active.
`raw_fiber` characterizes equality of the whole answer table by
agreement on the active addresses. Inactive addresses are free.
`signed_literal` complements the full activity on a negative matched
query. The recursive positive expansion has total cost at most 2s.
At level one the inactive-list estimate is made with the actual
oracle fixed. Restart with only the raw addresses and off-block
free data fixed. Union over all lists without conditioning on the
first estimate. The finite union inequality is `restart`. Requiring
literal preservation for 2^n different inactive rows already needs
2^n entries, as `shared_list_failure` shows.

A path through j code rows starts at length at least L^(D^j), with
L = d+2+(d+1)n. A cap n^(D^(h+1)) therefore permits at most h rows.
Spend one projection on each code depth and one on each of the
innermost k−1 quantified layers. This leaves one universal layer.
`fresh_round` proves the averaging bound with an independent next
law. The record has a literal position, old subset index, answer
and batch-end bit. Recover the earliest possible term after each
restriction, then restore the recorded live rows. Lean proves these
steps given local preservation and position hypotheses and uses
Track 117's switching inequality with the exact mass ratio. The
general construction of the decision tree, the canonical path
and the decoder laws from an arbitrary DNF are paper obligations.

For the final CNFs, choosing a batch of b inputs protects at least
b/8 violated clauses with probability at least 1/8 under the stated
mean bound. Probe on the tentative zeros and restart at each new
one. Fewer than b/32 discoveries leave at least 3b/32 certifications
without a discovered one. Use the posterior m/(2m−a) ≤ 2/3 when
2a ≤ m. This conditions on the deterministic transcript only. The
moment, transcript-product and hit-union arguments in Track 117
supply background lemmas. Lean proves the protection, discovery
and posterior arithmetic. It does not construct the full batch
algorithm or its joint law.

`one_oracle` uses Track 113's simultaneous failure theorem, under
explicit machine translations and summable estimates on one
probability space. The paper supplies those translations, the
projection distribution and the advice union bounds. The unrestricted
claim concerns level one only. At higher levels the target at k+h
defeats advised Π_k under the query cap or syntactic depth h. No
same-level unrestricted separation for k ≥ 2 follows here.
Fortnow Problem 6.1 remains open.
